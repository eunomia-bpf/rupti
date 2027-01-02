use super::{
    common::valid,
    counter_ops::{
        client_create_ops, client_device_ops, validate_opened_fd, ClientState, CounterOs, MAX_GPUS,
    },
    counters::{raw_open_node, rm_from_ids, with_cuda, SysCounterOs},
    pc_stream::{
        pc_stream_close_ops, pc_stream_drain_ops, pc_stream_open_ops, pc_stream_start_ops,
        pc_stream_stop_ops, PcStreamOs, PcStreamState,
    },
    profiler::{
        rupti_pc_program_topology, rupti_pm_exec, rupti_pm_open, rupti_pm_start, rupti_pm_stop,
        rupti_pm_topology_credits, rupti_pm_update, rupti_rm_free, rupti_rm_map, rupti_rm_unmap,
        Mapping,
    },
    profiler_ops::{MapState, RmIds},
    rm::close,
    SavedErrno,
};
use crate::{
    pc::{Partial, Sample},
    pma::ChipProfile,
    rm_proto::{Batch, Cursor, Stream, Topology},
};
use core::{
    cell::UnsafeCell,
    mem::size_of,
    ptr::null_mut,
    sync::atomic::{AtomicBool, Ordering},
};

const PARTIAL_COUNT: usize = 2048;
const PARTIAL_BYTES: usize = PARTIAL_COUNT * size_of::<Partial>();
const PROT_RW: i32 = 3;
const MAP_PRIV_ANON: i32 = 0x22;

extern "C" {
    fn getpid() -> i32;
    fn getpagesize() -> i32;
    fn mmap(p: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut u8;
    fn munmap(p: *mut u8, len: usize) -> i32;
}

struct PcSlotData {
    pid: i32,
    state: PcStreamState,
    partials: *mut Partial,
    // Pre-allocated drain snapshot scratch: `pc_stream_drain_ops`
    // copies `partials` here before decoding so an ack failure can
    // restore it, without a 32 KiB stack array per drain.
    saved_partials: *mut Partial,
}

struct PcSlot {
    busy: AtomicBool,
    data: UnsafeCell<Option<PcSlotData>>,
}
unsafe impl Sync for PcSlot {}

static PC_SLOTS: [PcSlot; MAX_GPUS] = [const {
    PcSlot {
        busy: AtomicBool::new(false),
        data: UnsafeCell::new(None),
    }
}; MAX_GPUS];

fn access_pc(ordinal: u32, op: impl FnOnce(&mut Option<PcSlotData>) -> i32) -> i32 {
    let _e = SavedErrno::new();
    let Some(slot) = PC_SLOTS.get(ordinal as usize) else {
        return -22;
    };
    if slot.busy.swap(true, Ordering::Acquire) {
        return -16;
    }
    let rc = op(unsafe { &mut *slot.data.get() });
    slot.busy.store(false, Ordering::Release);
    rc
}

fn alloc_partials() -> *mut Partial {
    let p = unsafe { mmap(null_mut(), PARTIAL_BYTES, PROT_RW, MAP_PRIV_ANON, -1, 0) };
    if p as isize == -1 {
        null_mut()
    } else {
        p.cast::<Partial>()
    }
}

fn free_partials(p: *mut Partial) {
    if !p.is_null() {
        unsafe {
            let _ = munmap(p.cast::<u8>(), PARTIAL_BYTES);
        }
    }
}

struct SysPcStreamOs {
    inner: SysCounterOs,
}

impl PcStreamOs for SysPcStreamOs {
    fn open_device(&mut self, ordinal: u32) -> (i32, RmIds, i32, Topology) {
        let (crc, client_opt) = client_create_ops(&mut self.inner);
        let Some(mut client): Option<ClientState> = client_opt else {
            return (
                crc,
                RmIds {
                    fd: -1,
                    client: 0,
                    parent: 0,
                    object: 0,
                },
                -1,
                Topology::default(),
            );
        };
        let (drc, top_opt) = client_device_ops(&mut self.inner, &mut client, ordinal);
        let Some(top) = top_opt else {
            return (drc, client.root, client.gpu, Topology::default());
        };
        (0, client.root, client.gpu, top)
    }

    fn getpagesize(&self) -> i32 {
        unsafe { getpagesize() }
    }

    fn pm_open_pc(&mut self, profiler: RmIds) -> i32 {
        let r = rm_from_ids(profiler);
        unsafe { rupti_pm_open(&r, 0, 0, 0) }
    }

    fn rm_alloc_mem(
        &mut self,
        root: RmIds,
        device: u32,
        mem: u32,
        size: u64,
        page: u64,
        flags: u32,
    ) -> i32 {
        self.inner
            .rm_alloc_mem(root, device, mem, size, page, flags as u64)
    }

    fn pm_start_pc(&mut self, profiler: RmIds, s: &mut Stream) -> i32 {
        let r = rm_from_ids(profiler);
        unsafe { rupti_pm_start(&r, s, 1) }
    }

    fn pm_stop_pc(&mut self, profiler: RmIds, channel: u32) -> i32 {
        let r = rm_from_ids(profiler);
        unsafe { rupti_pm_stop(&r, channel, 1) }
    }

    fn pm_credits(&mut self, profiler: RmIds, channel: u32, top: &Topology) -> i32 {
        let r = rm_from_ids(profiler);
        unsafe { rupti_pm_topology_credits(&r, channel, top) }
    }

    fn pc_program(&mut self, profiler: RmIds, profile: &ChipProfile, top: &Topology) -> i32 {
        let r = rm_from_ids(profiler);
        unsafe { rupti_pc_program_topology(&r, profile, top) }
    }

    fn pc_disarm(&mut self, profiler: RmIds, profile: &ChipProfile, gr_off: u32) -> i32 {
        let r = rm_from_ids(profiler);
        let mut b = Batch::empty(1);
        if !b.write(gr_off, 0, u32::MAX, 1) {
            return -22;
        }
        unsafe { rupti_pm_exec(&r, profile, &mut b) }
    }

    fn pm_update(&mut self, profiler: RmIds, c: &mut Cursor) -> i32 {
        let r = rm_from_ids(profiler);
        unsafe { rupti_pm_update(&r, c) }
    }

    fn rm_map(&mut self, root: RmIds, m: &mut MapState) -> (i32, i32) {
        let raw_fd = raw_open_node(b"/dev/nvidiactl\0");
        let fd = validate_opened_fd(&mut self.inner, raw_fd);
        if fd < 0 {
            return (fd, -1);
        }
        let r = rm_from_ids(root);
        let mut map = Mapping {
            device: m.device,
            memory: m.memory,
            size: m.size,
            linear: m.linear,
            address: m.address as *mut u8,
        };
        let rc = unsafe { rupti_rm_map(&r, fd, &mut map) };
        if rc != 0 {
            unsafe { close(fd) };
            return (rc, -1);
        }
        m.linear = map.linear;
        m.address = map.address as usize;
        (0, fd)
    }

    fn rm_unmap(&mut self, root: RmIds, map_fd: i32, m: &mut MapState) -> i32 {
        let r = rm_from_ids(root);
        let mut map = Mapping {
            device: m.device,
            memory: m.memory,
            size: m.size,
            linear: m.linear,
            address: m.address as *mut u8,
        };
        let rc = unsafe { rupti_rm_unmap(&r, &mut map) };
        m.linear = map.linear;
        m.address = map.address as usize;
        let _ = map_fd;
        rc
    }

    fn rm_free(&mut self, r: RmIds) -> i32 {
        let rm = rm_from_ids(r);
        unsafe { rupti_rm_free(&rm) }
    }

    fn close_fds(&mut self, ctl_fd: i32, gpu_fd: i32, map_fd: i32) {
        for fd in [map_fd, gpu_fd, ctl_fd] {
            if fd >= 3 {
                unsafe { close(fd) };
            }
        }
    }

    fn read_packet(&self, base: usize, off: u64) -> [u8; 32] {
        let mut out = [0u8; 32];
        let src = (base as *const u8).wrapping_add(off as usize);
        unsafe {
            core::ptr::copy_nonoverlapping(src, out.as_mut_ptr(), 32);
        }
        out
    }

    fn acquire_fence(&mut self) {
        core::sync::atomic::fence(Ordering::Acquire);
    }
}

fn cur_pid() -> i32 {
    unsafe { getpid() }
}

fn owner_matches(slot: &Option<PcSlotData>) -> bool {
    slot.as_ref().is_some_and(|d| d.pid == cur_pid())
}

#[no_mangle]
pub extern "C" fn rupti_pc_stream_open(ordinal: u32, hw_buffer_bytes: usize) -> i32 {
    access_pc(ordinal, |slot| {
        if owner_matches(slot) {
            return -16;
        }
        if let Some(inherited) = slot.take() {
            // Inherited from parent after fork: detach metadata without
            // touching parent fds, but free the child's own partials
            // mappings so the anonymous mappings are not leaked.
            free_partials(inherited.partials);
            free_partials(inherited.saved_partials);
        }
        let partials = alloc_partials();
        if partials.is_null() {
            return -12;
        }
        let saved_partials = alloc_partials();
        if saved_partials.is_null() {
            free_partials(partials);
            return -12;
        }
        let mut opened: Option<PcStreamState> = None;
        let rc = with_cuda(ordinal, |cuda| {
            let mut os = SysPcStreamOs {
                inner: SysCounterOs { now: None, cuda },
            };
            let (rc, st) = pc_stream_open_ops(&mut os, ordinal, hw_buffer_bytes as u64);
            opened = st;
            rc
        });
        if rc != 0 {
            free_partials(partials);
            free_partials(saved_partials);
            return rc;
        }
        if let Some(state) = opened {
            *slot = Some(PcSlotData {
                pid: cur_pid(),
                state,
                partials,
                saved_partials,
            });
            0
        } else {
            free_partials(partials);
            free_partials(saved_partials);
            -5
        }
    })
}

#[no_mangle]
pub extern "C" fn rupti_pc_stream_start(ordinal: u32) -> i32 {
    access_pc(ordinal, |slot| {
        if !owner_matches(slot) {
            return -19;
        }
        let Some(data) = slot.as_mut() else {
            return -19;
        };
        let mut os = SysPcStreamOs {
            inner: SysCounterOs {
                now: None,
                cuda: Err(1),
            },
        };
        let partials = unsafe { core::slice::from_raw_parts_mut(data.partials, PARTIAL_COUNT) };
        pc_stream_start_ops(&mut os, &mut data.state, partials)
    })
}

#[no_mangle]
pub unsafe extern "C" fn rupti_pc_stream_drain(
    ordinal: u32,
    out: *mut Sample,
    max_out: usize,
    count_out: *mut usize,
    dropped_out: *mut u64,
    overflow_out: *mut i32,
) -> i32 {
    if !valid(count_out, 1)
        || !valid(dropped_out, 1)
        || !valid(overflow_out, 1)
        || (max_out > 0 && !valid(out, max_out))
    {
        return -22;
    }
    access_pc(ordinal, |slot| {
        if !owner_matches(slot) {
            return -19;
        }
        let Some(data) = slot.as_mut() else {
            return -19;
        };
        let mut os = SysPcStreamOs {
            inner: SysCounterOs {
                now: None,
                cuda: Err(1),
            },
        };
        let partials = unsafe { core::slice::from_raw_parts_mut(data.partials, PARTIAL_COUNT) };
        let saved_partials =
            unsafe { core::slice::from_raw_parts_mut(data.saved_partials, PARTIAL_COUNT) };
        let slice = if max_out == 0 {
            &mut [][..]
        } else {
            unsafe { core::slice::from_raw_parts_mut(out, max_out) }
        };
        let (rc, count, dropped, overflow) =
            pc_stream_drain_ops(&mut os, &mut data.state, partials, saved_partials, slice);
        if rc == 0 {
            unsafe {
                *count_out = count;
                *dropped_out = dropped;
                *overflow_out = i32::from(overflow);
            }
        }
        rc
    })
}

#[no_mangle]
pub extern "C" fn rupti_pc_stream_stop(ordinal: u32) -> i32 {
    access_pc(ordinal, |slot| {
        if !owner_matches(slot) {
            return -19;
        }
        let Some(data) = slot.as_mut() else {
            return -19;
        };
        let mut os = SysPcStreamOs {
            inner: SysCounterOs {
                now: None,
                cuda: Err(1),
            },
        };
        pc_stream_stop_ops(&mut os, &mut data.state)
    })
}

#[no_mangle]
pub extern "C" fn rupti_pc_stream_close(ordinal: u32) -> i32 {
    access_pc(ordinal, |slot| {
        if !owner_matches(slot) {
            return -19;
        }
        let Some(mut data) = slot.take() else {
            return -19;
        };
        let mut os = SysPcStreamOs {
            inner: SysCounterOs {
                now: None,
                cuda: Err(1),
            },
        };
        let rc = pc_stream_close_ops(&mut os, &mut data.state);
        free_partials(data.partials);
        free_partials(data.saved_partials);
        rc
    })
}
