// Drive the production setup, programming and rollback paths through RM frames.
#![allow(dead_code)]
#[path = "../../src/ffi/common.rs"]
mod common;
#[path = "../../src/ffi/gpu.rs"]
mod gpu;
mod rm_handles;

macro_rules! test_cstr {
    ($value:literal) => {
        std::ffi::CStr::from_bytes_with_nul(concat!($value, "\0").as_bytes()).unwrap()
    };
}
use rupti::cupti_ops;
mod counters {
    include!("../../src/ffi/counters.rs");

    pub(super) fn stream_acc() -> super::counter_ops::StreamAcc {
        let mut acc = None;
        assert_eq!(
            access(0, |_, state| {
                acc = Some(state.as_ref().unwrap().owned.as_ref().unwrap().stream);
                0
            }),
            0
        );
        acc.unwrap()
    }

    pub(super) fn stream_state() -> (bool, usize) {
        let mut result = (false, 0);
        let rc = access(0, |_, state| {
            let client = state.as_ref().unwrap().owned.as_ref().unwrap();
            result = (client.stream.streaming, client.armed_count);
            0
        });
        assert_eq!(rc, 0);
        result
    }

    pub(super) fn reprogram_muxes() {
        use super::counter_ops::*;
        assert_eq!(
            access(0, |_, state| {
                let c = state.as_mut().unwrap().owned.as_mut().unwrap();
                let mut os = SysCounterOs {
                    now: None,
                    cuda: Err(1),
                };
                let topo = (c.gpcs, c.max_tpc, &c.gpc_masks);
                let v = c.programmed.unwrap();
                let prof = client_profiler(c.root);
                let before = c.mux.dirty;
                assert_ne!(before, 0);
                assert_ne!(
                    program_stream_muxes_ops(
                        &mut os,
                        prof,
                        v,
                        topo,
                        &mut [pma::SlotFailure::none(); 13],
                        &mut 0,
                        &mut c.mux
                    ),
                    0
                );
                assert_eq!(before, c.mux.dirty);
                assert_eq!(
                    before as usize,
                    c.mux.pending.iter().filter(|&&b| b).count()
                );
                0
            }),
            0
        );
    }

    pub(super) fn armed_bases() -> Vec<u32> {
        let mut bases = Vec::new();
        let rc = access(0, |_, state| {
            let client = state.as_ref().unwrap().owned.as_ref().unwrap();
            bases.extend_from_slice(&client.armed_bases[..client.armed_count]);
            0
        });
        assert_eq!(rc, 0);
        bases
    }

    #[test]
    fn counter_low_fd() {
        if std::env::var_os("RUPTI_TEST_LOW_FD").is_none() {
            assert!(std::process::Command::new(std::env::current_exe().unwrap())
                .arg("counter_low_fd")
                .env("RUPTI_TEST_LOW_FD", "1")
                .status()
                .unwrap()
                .success());
            return;
        }
        use super::{rm, DRIVER};
        for low in [0, 1, 2] {
            let saved = unsafe { rm::fcntl(low, 1030, 3) };
            assert!(saved >= 3);
            unsafe { rm::close(low) };
            DRIVER.take();
            let fd = raw_open_node(b"/dev/nvidiactl\0");
            let d = DRIVER.take();
            assert_eq!(d.opened, [low]);
            assert_eq!(d.closed, [low]);
            assert_eq!(unsafe { rm::fcntl(low, 1) }, -1);
            assert!(fd >= 3);
            assert_eq!(unsafe { rm::fcntl(fd, 1) }, 1);
            unsafe { rm::close(fd) };
            assert_eq!(unsafe { rm::fcntl(saved, 1030, low) }, low);
            unsafe { rm::close(saved) };
        }
    }

    pub(super) extern "C" fn now() -> u64 {
        1
    }

    #[test]
    fn subdevice_allocation_retry_preserves_fd_ownership() {
        use super::counter_ops::{client_create_ops, client_drop_ops, client_subdevice_ops};
        use super::{Driver, DRIVER};

        for fail_class in [0x80, 0x2080] {
            DRIVER.replace(Driver {
                card_info: true,
                fail_class,
                ..Default::default()
            });
            let mut os = SysCounterOs {
                now: None,
                cuda: Err(1),
            };
            let mut client = client_create_ops(&mut os).1.unwrap();
            let (rc, sub, matched) = client_subdevice_ops(&mut os, &mut client, 0);
            assert_eq!(
                (rc, sub.is_none(), matched, client.gpu),
                (0x56, true, false, -1)
            );
            DRIVER.with_borrow_mut(|d| {
                assert_eq!(d.opened.len(), 2);
                assert_eq!(d.closed, [d.opened[1]]);
                assert!(!d.handles.device && !d.handles.subdevice);
                d.minors.clear();
                d.fail_class = 0;
            });

            let (rc, sub, _) = client_subdevice_ops(&mut os, &mut client, 0);
            assert_eq!((rc, sub.is_some()), (0, true));
            let gpu = client.gpu;
            assert!(gpu >= 3);
            let (rc, sub, matched) = client_subdevice_ops(&mut os, &mut client, 0);
            assert_eq!(
                (rc, sub.is_none(), matched, client.gpu),
                (-16, true, false, gpu)
            );
            DRIVER.with_borrow(|d| {
                assert!(d.handles.device && d.handles.subdevice);
                assert_eq!(d.card_queries, 2);
                assert_eq!(d.opened, [client.root.fd, d.opened[1], gpu]);
                assert_eq!(d.closed, [d.opened[1]]);
            });
            assert_eq!(client_drop_ops(&mut os, &mut client), 0);
            let d = DRIVER.take();
            assert_eq!(d.closed, [d.opened[1], gpu, d.opened[0]]);
        }
    }

    #[test]
    fn minor_identity_and_stat_retries() {
        use super::{Driver, DRIVER};
        let path = b"/dev/nvidia0\0\0\0";
        let mut os = SysCounterOs {
            now: None,
            cuda: Err(1),
        };
        for rdev in [0x103, 0xc301] {
            DRIVER.replace(Driver::default());
            assert_eq!(os.nvidia_minor_exists(path, 0), 1);
            DRIVER.with_borrow_mut(|d| d.rdev = Some(rdev));
            assert_eq!(os.nvidia_minor_exists(path, 0), 0);
            assert_eq!(os.open_nvidia_minor(path, 0), -19);
            let d = DRIVER.take();
            assert_eq!(d.closed, d.opened);
        }
        for stat_interruptions in [63, 64] {
            DRIVER.replace(Driver {
                stat_interruptions,
                ..Default::default()
            });
            let fd = os.open_nvidia_minor(path, 0);
            if stat_interruptions == 64 {
                assert_eq!(fd, -4);
            } else {
                assert!(fd >= 3);
                os.close_fd(fd);
            }
            let d = DRIVER.take();
            assert_eq!(d.stat_calls, 64);
            assert_eq!(d.closed, d.opened);
        }
    }

    #[test]
    fn odd_peak_sequence_is_busy() {
        let _guard = super::AUTO_ORD0_LOCK.lock().unwrap();
        assert_eq!(
            access(14, |slot, _| {
                let mut out = [11, 12, 13];
                slot.peak_seq.fetch_add(1, Ordering::AcqRel);
                let rc = unsafe { rupti_pm_peaks(14, &mut out) };
                slot.peak_seq.fetch_add(1, Ordering::Release);
                assert_eq!(rc, -16);
                assert_eq!(out, [11, 12, 13]);
                0
            }),
            0
        );
    }

    #[test]
    fn same_pid_peak_replacement() {
        let _guard = super::AUTO_ORD0_LOCK.lock().unwrap();
        let source = Source {
            profiler: RmIds {
                fd: 4,
                client: 10,
                parent: 11,
                object: 12,
            },
            subdevice: 11,
            ordinal: 14,
            registers: [4; 5],
            read_end: 4096,
        };
        let read_peaks = |out: &mut [u64; 3]| unsafe { rupti_pm_peaks(14, out) };
        let initialized = AtomicU64::new(0);
        let attach_session = |clock| {
            super::DRIVER.with_borrow_mut(|d| d.cuda_reply = Some((36, 0, clock)));
            assert_eq!(unsafe { rupti_pm_attach(&source) }, 0);
            let mut peaks = [0; 3];
            assert_eq!(read_peaks(&mut peaks), 0);
            let [dram, lts, generation] = peaks;
            assert_ne!(generation, 0);
            assert_eq!([dram, lts], [clock as u64 * 1_984_000, 0]);
            let observed = clock as u64 * 1000;
            assert_eq!(
                access(14, |slot, _| {
                    update_lts_peak(slot, observed);
                    0
                }),
                0
            );
            assert_eq!(read_peaks(&mut peaks), 0);
            assert_eq!(peaks, [dram, observed, generation]);
            initialized.store(generation, Ordering::Release);
            peaks
        };
        let mut sessions = vec![attach_session(1_000_000)];
        let start = std::sync::Barrier::new(2);
        std::thread::scope(|scope| {
            let reader = scope.spawn(|| {
                let mut initial = [0; 3];
                let rc = read_peaks(&mut initial);
                start.wait();
                assert_eq!(rc, 0);
                let mut reads = vec![initial];
                for _ in 0..100_000 {
                    let mut out = [u64::MAX; 3];
                    let ready = initialized.load(Ordering::Acquire);
                    match read_peaks(&mut out) {
                        0 => {
                            // A zero LTS rate is valid only before the first observation.
                            assert!(out[1] != 0 || out[2] > ready);
                            reads.push(out);
                        }
                        -16 | -19 => assert_eq!(out, [u64::MAX; 3]),
                        rc => panic!("unexpected peak status {rc}"),
                    }
                }
                reads
            });
            start.wait();
            for i in 0..4096 {
                assert_eq!(rupti_pm_detach(14), 0);
                let next = attach_session(if i % 2 == 0 { 2_000_000 } else { 1_000_000 });
                assert!(next[2] > sessions.last().unwrap()[2]);
                sessions.push(next);
            }
            // Other ordinals may also allocate generations. Match the actual
            // publication, including the interval before its first LTS update.
            let reads = reader.join().unwrap();
            let mut previous = 0;
            for [dram, lts, generation] in reads {
                assert!(generation >= previous);
                previous = generation;
                let i = sessions
                    .binary_search_by_key(&generation, |p| p[2])
                    .unwrap();
                assert_eq!(dram, sessions[i][0]);
                assert!(lts == 0 || lts == sessions[i][1]);
            }
        });
        assert_eq!(rupti_pm_detach(14), 0);
        super::DRIVER.take();
    }

    pub(super) fn check_busy_peaks(ordinal: u32, expected: [u64; 2]) {
        assert_eq!(
            access(ordinal, |slot, _| {
                let generation = slot.peak_gen.load(Ordering::Acquire);
                assert_ne!(generation, 0);
                assert_eq!(rupti_pm_auto_open(ordinal), -16);
                std::thread::scope(|scope| {
                    for _ in 0..4 {
                        scope.spawn(|| {
                            for _ in 0..256 {
                                let mut peaks = [u64::MAX; 3];
                                assert_eq!(unsafe { rupti_pm_peaks(ordinal, &mut peaks) }, 0);
                                assert_eq!(peaks, [expected[0], expected[1], generation]);
                            }
                        });
                    }
                });
                0
            }),
            0
        );
    }

    pub(super) fn check_stream_clock(prev_ts: u64, khz: u32) {
        let rc = access(0, |_, state| {
            let stream = &state.as_ref().unwrap().owned.as_ref().unwrap().stream;
            assert_eq!((stream.prev_ts, stream.lts_clk_khz), (prev_ts, khz));
            0
        });
        assert_eq!(rc, 0);
    }

    pub(super) fn check_fork() {
        extern "C" {
            fn fork() -> i32;
            fn waitpid(pid: i32, status: *mut i32, flags: i32) -> i32;
            fn _exit(code: i32) -> !;
        }
        let mut peaks = [1, 2, 3];
        let child = unsafe { fork() };
        assert!(child >= 0);
        if child == 0 {
            let rc = unsafe { rupti_pm_peaks(0, &mut peaks) };
            unsafe { _exit(i32::from(rc != -19 || peaks != [1, 2, 3])) };
        }
        let mut status = -1;
        assert_eq!(unsafe { waitpid(child, &mut status, 0) }, child);
        assert_eq!(status, 0);
    }

    #[test]
    fn borrowed_devices() {
        let _guard = super::AUTO_ORD0_LOCK.lock().unwrap();
        let barrier = std::sync::Barrier::new(2);
        std::thread::scope(|scope| {
            for ordinal in [1, 15] {
                let gate = &barrier;
                scope.spawn(move || {
                    let source = Source {
                        profiler: RmIds {
                            fd: 4,
                            client: 10,
                            parent: 11,
                            object: 12,
                        },
                        subdevice: 11,
                        ordinal,
                        registers: [ordinal * 4; 5],
                        read_end: 4096,
                    };
                    super::DRIVER.with_borrow_mut(|d| {
                        d.cuda_reply = Some((36, 0, 3_996_000));
                        d.integrated = ordinal == 15;
                    });
                    let extra = [ordinal * 8; 15];
                    assert_eq!(unsafe { rupti_pm_attach_full(&source, &extra, 64) }, 0);
                    assert_eq!(unsafe { rupti_pm_attach(&source) }, -16);
                    gate.wait();
                    assert_eq!(rupti_pm_auto_open(ordinal), 0);
                    assert_eq!(rupti_pm_auto_close(ordinal), 0);
                    let dram = if ordinal == 15 { 0 } else { 7_928_064_000_000 };
                    check_busy_peaks(ordinal, [dram, 0]);
                    let mut sample = FullSnapshot::default();
                    assert_eq!(
                        unsafe { rupti_pm_snapshot_full(ordinal, Some(now), &mut sample) },
                        0
                    );
                    assert_eq!(sample.words[..5], source.registers);
                    assert_eq!(sample.words[5..], extra);
                    assert_eq!(sample.peak_warps, 64);
                    assert_eq!(rupti_pm_detach(ordinal), 0);
                    let mut peaks = [0; 3];
                    assert_eq!(unsafe { rupti_pm_peaks(ordinal, &mut peaks) }, -19);
                    // Without RM width, borrowed sources need a discrete CUDA device.
                    super::DRIVER.with_borrow_mut(|d| {
                        d.fb_width = Some(0);
                        d.memory_width = 8192;
                    });
                    assert_eq!(unsafe { rupti_pm_attach(&source) }, 0);
                    assert_eq!(unsafe { rupti_pm_peaks(ordinal, &mut peaks) }, 0);
                    let dram = if ordinal == 15 { 0 } else { 8_183_808_000_000 };
                    assert_eq!(peaks[..2], [dram, 0]);
                    assert_ne!(peaks[2], 0);
                    assert_eq!(rupti_pm_detach(ordinal), 0);
                    let d = super::DRIVER.take();
                    assert_eq!((d.lib_opens, d.lib_closes), (2, 2));
                    if d.integrated {
                        assert_eq!(d.attributes, [18, 18]);
                    } else {
                        assert_eq!(d.attributes, [18, 36, 18, 36, 37]);
                    }
                    assert_eq!(
                        unsafe { rupti_pm_snapshot_full(ordinal, Some(now), &mut sample) },
                        -19
                    );
                });
            }
        });
        assert_eq!(rupti_pm_auto_open(16), -22);
    }
}
#[path = "../../src/ffi/profiler.rs"]
mod profiler;
#[path = "../../src/ffi/pc_stream.rs"]
mod pc_stream_ffi;
use common::{__errno_location, SavedErrno};
use rupti::ring;
use rupti::{
    counter_ops, fecs, pc, pc_stream,
    pma::{self, *},
    profiler_ops, report,
    ring::Record,
    rm_proto::{self, *},
};
use std::cell::RefCell;

struct Driver {
    gpu_time: u64,
    fail_sample: i32,
    ack_overflow: bool,
    fail_query_overflow: bool,
    setup_bytes: u64,
    mode: u32,
    calls: Vec<u32>,
    card_info: bool,
    two_gpus: bool,
    duplicate: bool,
    tied_keys: bool,
    visible: Option<&'static std::ffi::CStr>,
    order: Option<&'static std::ffi::CStr>,
    probes: Vec<u32>,
    probe_error: i32,
    pci_error_id: u32,
    info_error: u32,
    fail_class: u32,
    driver_prefix: [u8; 4],
    pre_545_status: u32,
    credit_requests: Vec<Vec<[u16; 2]>>,
    disabled_banks: Vec<u32>,
    map_status: u32,
    set_reply: u8,
    set_status: u32,
    total_status: u32,
    pool_status: u32,
    legacy_status: u32,
    mem_attrs: Vec<(usize, u32)>,
    handles: rm_handles::Handles,
    rdev: Option<u64>,
    stat_interruptions: usize,
    stat_calls: usize,
    minors: Vec<u32>,
    cuda_reply: Option<(i32, i32, i32)>, // key (0 for device), status, value
    lib_opens: usize,
    lib_closes: usize,
    attributes: Vec<i32>,
    fb_width: Option<u32>,
    integrated: bool,
    dma_overflow: bool,
    batch_error: isize,
    truncate_activation: bool,
    partial_activation: bool,
    activation_bytes: u64,
    committed_program_reply: Option<(u32, Result<u32, isize>)>, // offset (zero for all), count or ioctl error
    fail_query: usize,
    arrive_after_ack: u64,
    overflow_after_ack: bool,
    overflow_query: usize,
    next_ack_error: isize,
    skew_query: usize,
    skew_put: Option<u64>,
    cursor_reads: usize,
    refill_packets: usize,
    shutdowns: Vec<Vec<(u32, u32, u32)>>,
    batch_reply: Option<(u32, u32)>, // (submitted, returned) for a successful ioctl
    program_error: Option<(u32, isize)>,
    unit_error: Option<(u32, isize)>,
    reject_write: Option<u32>,
    reject_mux: Option<(u32, u32)>,
    reject_trigger: Option<u32>,
    reject_units: bool,
    reject_muxes: bool,
    reject_disarm: bool,
    rejected_batches: usize,
    registers: std::collections::BTreeMap<u32, u32>,
    stop_batches: usize,
    fb_error: bool,
    lts_count: u32,
    memory_width: i32,
    opened: Vec<i32>,
    closed: Vec<i32>,
    card_queries: usize,
    interruptions: usize,
    card_error: isize,
    credits: Vec<u16>,
    writes: Vec<(u32, u32)>,
    freed: usize,
    mapped: usize,
    unmapped: usize,
    arch: u32,
    impl_id: u32,
    gpc_mask: u64,
    tpc_mask: u64,
    first_gpc_mask: u64,
    max_tpc_val: u32,
    extra_pools: bool,
    pool_caps: (u16, u16),
    fbp_mapping: Option<u8>,
    total: u32,
    fb_counts: [u32; 3],
    fbp_mask: u32,
    fail_release: u32,
    release_enodev: bool,
    stream_freed: bool,
    unmap_error: u32,
    reject_read: Option<u32>,
    dma_avail: u64,
    dma_consumed: u64,
    ack_error: isize,
    dma_packets: Vec<[u32; 8]>,
    packets_before_wrap: usize,
}

impl Default for Driver {
    fn default() -> Self {
        Self {
            gpu_time: 100,
            fail_sample: 0,
            ack_overflow: false,
            fail_query_overflow: false,
            setup_bytes: 0,
            mode: 0,
            calls: Vec::new(),
            card_info: false,
            two_gpus: false,
            duplicate: false,
            tied_keys: false,
            visible: None,
            order: None,
            probes: Vec::new(),
            probe_error: 0,
            pci_error_id: 0,
            info_error: 0,
            fail_class: 0,
            driver_prefix: *b"535.",
            pre_545_status: 0,
            credit_requests: Vec::new(),
            disabled_banks: Vec::new(),
            map_status: 0,
            set_reply: 0,
            set_status: 0,
            total_status: 0,
            pool_status: 0,
            legacy_status: 0,
            mem_attrs: Vec::new(),
            handles: Default::default(),
            rdev: None,
            stat_interruptions: 0,
            stat_calls: 0,
            minors: Vec::new(),
            cuda_reply: None,
            lib_opens: 0,
            lib_closes: 0,
            attributes: Vec::new(),
            fb_width: None,
            integrated: false,
            dma_overflow: false,
            batch_error: 0,
            truncate_activation: false,
            partial_activation: false,
            activation_bytes: 0,
            committed_program_reply: None,
            fail_query: 0,
            arrive_after_ack: 0,
            overflow_after_ack: false,
            overflow_query: 0,
            next_ack_error: 0,
            skew_query: 0,
            skew_put: None,
            cursor_reads: 0,
            refill_packets: 0,
            shutdowns: Vec::new(),
            batch_reply: None,
            program_error: None,
            unit_error: None,
            reject_write: None,
            reject_mux: None,
            reject_trigger: None,
            reject_units: false,
            reject_muxes: false,
            reject_disarm: false,
            rejected_batches: 0,
            registers: Default::default(),
            stop_batches: 0,
            fb_error: false,
            lts_count: 0,
            memory_width: 0,
            opened: Vec::new(),
            closed: Vec::new(),
            card_queries: 0,
            interruptions: 0,
            card_error: 0,
            credits: Vec::new(),
            writes: Vec::new(),
            freed: 0,
            mapped: 0,
            unmapped: 0,
            arch: 0,
            impl_id: 0,
            gpc_mask: 0,
            tpc_mask: 0,
            first_gpc_mask: 0,
            max_tpc_val: 0,
            extra_pools: false,
            pool_caps: (20, 20),
            fbp_mapping: None,
            total: 352,
            fb_counts: [1, 8, 16],
            fbp_mask: 1,
            fail_release: 0,
            release_enodev: false,
            stream_freed: false,
            unmap_error: 0,
            reject_read: None,
            dma_avail: 0,
            dma_consumed: 0,
            ack_error: 0,
            dma_packets: Vec::new(),
            packets_before_wrap: 0,
        }
    }
}

thread_local! {static DRIVER:RefCell<Driver>=RefCell::new(Driver::default());}

mod rm {
    use super::*;
    use std::ffi::{c_char, c_void, CStr};
    use std::fs::File;
    use std::os::fd::{FromRawFd, IntoRawFd, OwnedFd};

    extern "C" {
        pub(super) fn fcntl(fd: i32, cmd: i32, ...) -> i32;
    }
    pub(super) fn driver_prefix() -> [u8; 4] {
        DRIVER.with_borrow(|d| d.driver_prefix)
    }
    pub(super) unsafe fn getenv(name: *const c_char) -> *const c_char {
        DRIVER.with_borrow(|d| {
            match CStr::from_ptr(name).to_bytes() {
                b"CUDA_VISIBLE_DEVICES" => d.visible,
                b"CUDA_DEVICE_ORDER" => d.order,
                _ => panic!("unexpected variable"),
            }
            .map_or(core::ptr::null(), CStr::as_ptr)
        })
    }
    pub(super) fn minor_exists(path: &[u8; 15], minor: u32) -> i32 {
        let m = CStr::from_bytes_until_nul(path)
            .unwrap()
            .to_str()
            .unwrap()
            .strip_prefix("/dev/nvidia")
            .unwrap()
            .parse()
            .unwrap();
        assert_eq!(m, minor);
        gpu::probe_minor(|| {
            DRIVER.with_borrow_mut(|d| {
                d.probes.push(m);
                if m == 0 && d.probes.len() == 1 && d.probe_error != 0 {
                    return Err(d.probe_error);
                }
                assert!(matches!(m, 0 | 1 | 17 | 18));
                Ok(counter_ops::is_nvidia_minor_dev(
                    0o020000,
                    d.rdev.unwrap_or(0xc300 | m as u64),
                    minor,
                ))
            })
        })
    }

    pub(super) fn fd_stat(fd: i32) -> Result<(u32, u64), i32> {
        DRIVER.with_borrow_mut(|d| {
            assert_eq!(d.opened.last(), Some(&fd));
            d.stat_calls += 1;
            if d.stat_calls <= d.stat_interruptions {
                return Err(4);
            }
            Ok((
                0o020000,
                d.rdev.unwrap_or(0xc300 | *d.minors.last().unwrap() as u64),
            ))
        })
    }

    pub(super) unsafe fn close(fd: i32) -> i32 {
        DRIVER.with_borrow_mut(|d| d.closed.push(fd));
        drop(unsafe { OwnedFd::from_raw_fd(fd) });
        0
    }

    pub(super) unsafe fn dlopen(_: *const c_char, _: i32) -> *mut c_void {
        DRIVER.with_borrow_mut(|d| d.lib_opens += 1);
        if DRIVER.with_borrow(|d| d.cuda_reply.is_some()) {
            core::ptr::dangling_mut()
        } else {
            core::ptr::null_mut()
        }
    }
    pub(super) unsafe fn dlclose(_: *mut c_void) -> i32 {
        DRIVER.with_borrow_mut(|d| d.lib_closes += 1);
        0
    }
    pub(super) unsafe fn dlsym(_: *mut c_void, name: *const c_char) -> *mut c_void {
        match unsafe { CStr::from_ptr(name) }.to_bytes() {
            b"cuDeviceGet" => device as *mut c_void,
            b"cuDeviceGetAttribute" => attribute as *mut c_void,
            _ => panic!("unexpected CUDA symbol"),
        }
    }
    unsafe extern "C" fn device(out: *mut i32, ordinal: i32) -> i32 {
        unsafe { *out = ordinal };
        DRIVER.with_borrow(|d| match d.cuda_reply {
            Some((0, rc, _)) => rc,
            _ => 0,
        })
    }
    unsafe extern "C" fn attribute(out: *mut i32, key: i32, _: i32) -> i32 {
        DRIVER.with_borrow_mut(|d| d.attributes.push(key));
        let (rc, value) = DRIVER.with_borrow(|d| match d.cuda_reply {
            Some((attr, rc, value)) if attr == key => (rc, value),
            Some((36, _, _)) if key == 33 => (0, 42),
            _ if key == 18 => (0, i32::from(d.integrated)),
            _ if key == 37 => (0, d.memory_width),
            _ => (0, 0),
        });
        unsafe { *out = value };
        rc
    }
    pub const IOCTL: usize = 16;

    pub unsafe fn syscall(n: usize, fd: usize, request: usize, arg: usize) -> isize {
        if matches!(n, 72 | 25) {
            assert_eq!((request, arg), (1030, 3));
            let dup = fcntl(fd as i32, 1030, 3);
            return if dup < 0 {
                -(*__errno_location() as isize)
            } else {
                dup as isize
            };
        }
        if n != IOCTL {
            let path = CStr::from_ptr(request as *const i8).to_str().unwrap();
            if path != "/dev/nvidiactl" {
                let m = path.strip_prefix("/dev/nvidia").unwrap().parse().unwrap();
                DRIVER.with_borrow_mut(|d| d.minors.push(m));
                assert!(matches!(m, 0 | 1 | 17 | 18));
            }
            // Use a sparse temp file so rupti_rm_map's mmap(MAP_SHARED, fd, 0) succeeds cleanly!
            let tmp = std::env::temp_dir().join(format!(
                "rupti_mock_dma_{}_{}.bin",
                std::process::id(),
                std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .unwrap()
                    .as_nanos()
            ));
            let f = std::fs::OpenOptions::new()
                .read(true)
                .write(true)
                .create(true)
                .truncate(true)
                .open(&tmp)
                .unwrap();
            let _ = std::fs::remove_file(&tmp);
            f.set_len(64 << 20).unwrap();
            let fd = f.into_raw_fd();
            DRIVER.with_borrow_mut(|d| d.opened.push(fd));
            return fd as isize;
        }
        if request == NV_ESC_CARD_INFO {
            let rc = DRIVER.with_borrow_mut(|d| {
                d.card_queries += 1;
                if d.card_queries <= d.interruptions {
                    -4
                } else if d.card_info {
                    d.card_error
                } else {
                    -25 // Legacy driver without CARD_INFO (ENOTTY).
                }
            });
            if rc != 0 {
                return rc;
            }
            let cards = &mut *(arg as *mut [CardInfo; 32]);
            cards[0].valid = 1;
            cards[0].gpu_id = 3;
            let first = DRIVER.with_borrow(|d| if d.probe_error == 0 { 17 } else { 0 });
            cards[0].minor_number = first;
            // A failed CUDA call must not look like a successful PCI (0, 0, 0) match.
            cards[0].pci_info.bus = 42;
            if DRIVER.with_borrow(|d| d.two_gpus) {
                cards[31].valid = 1;
                cards[31].gpu_id = 4;
                cards[31].minor_number = first + 1;
                cards[31].pci_info.bus = DRIVER.with_borrow(|d| if d.duplicate { 42 } else { 2 });
                cards[31].pci_info.function = 1;
                if DRIVER.with_borrow(|d| d.tied_keys) {
                    cards[31].pci_info = cards[0].pci_info;
                }
            }
            return 0;
        }
        let mut unit_reply = None;
        if request == RM_CONTROL {
            let c = &*(arg as *const Control);
            if c.cmd == 0xb0cc0106
                && DRIVER.with_borrow_mut(|d| std::mem::take(&mut d.release_enodev))
            {
                return -19;
            }
            if c.cmd == 0xb0cc0109
                && (*(c.params as *const Cursor)).update != 0
                && DRIVER.with_borrow_mut(|d| {
                    if d.fail_query == 0 {
                        return false;
                    }
                    d.fail_query -= 1;
                    d.fail_query == 0
                })
            {
                (*(c.params as *mut Cursor)).overflow =
                    DRIVER.with_borrow(|d| u8::from(d.fail_query_overflow));
                return -5;
            }
            if c.cmd == 0xb0cc0109 && (*(c.params as *const Cursor)).consumed > 0 {
                assert_eq!((*(c.params as *const Cursor)).consumed & 31, 0);
                (*(c.params as *mut Cursor)).overflow =
                    DRIVER.with_borrow_mut(|d| u8::from(std::mem::take(&mut d.ack_overflow)));
                let rc = DRIVER.with_borrow_mut(|d| std::mem::take(&mut d.ack_error));
                if rc != 0 {
                    return rc;
                }
            }
            if c.cmd == 0xb0cc010a {
                let batch = &*(c.params as *const Batch);
                if batch.mode == 0 && matches!(batch.count, 1 | 29) {
                    if let Some((offset, reply)) = DRIVER.with_borrow(|d| d.committed_program_reply)
                    {
                        if (offset == 0 && batch.count == 29)
                            || batch.ops[..batch.count as usize].iter().any(|op| {
                                op.offset == offset && (batch.count == 29 || op.value != 0)
                            })
                        {
                            unit_reply = Some((c.params, reply));
                            if batch.count == 1 {
                                DRIVER.with_borrow_mut(|d| d.committed_program_reply = None);
                            }
                        }
                    }
                }
                if batch.count == 29 {
                    if let Some((offset, error)) = DRIVER.with_borrow(|d| d.unit_error) {
                        if offset == 0 || batch.ops[..29].iter().any(|op| op.offset == offset) {
                            return error;
                        }
                    }
                }
                if let Some((offset, error)) = DRIVER.with_borrow(|d| d.program_error) {
                    if batch.mode == 0
                        && ((batch.count == 1 && batch.ops[0].value != 0) || batch.count == 29)
                        && (offset == 0
                            || batch.ops[..batch.count as usize]
                                .iter()
                                .any(|op| op.offset == offset))
                    {
                        return error;
                    }
                }
                if batch.count >= 2
                    && batch.ops[0].offset == 0x24aafc
                    && batch.ops[0].value == 0
                    && batch.ops[1].offset == 0x24aa44
                    && batch.ops[1].value == 0
                {
                    let rc = DRIVER.with_borrow_mut(|d| {
                        if batch.mode == 0 {
                            d.shutdowns.push(
                                batch.ops[..batch.count as usize]
                                    .iter()
                                    .map(|op| (op.offset, op.value, op.mask))
                                    .collect(),
                            );
                        }
                        d.stop_batches += 1;
                        std::mem::take(&mut d.batch_error)
                    });
                    if rc != 0 {
                        return rc;
                    }
                }
            }
        }
        DRIVER.with_borrow_mut(|d| match request {
            0xc020462b => {
                let a = &mut *(arg as *mut Alloc);
                let status = match a.class {
                    0x41 => {
                        a.object = 123;
                        0
                    }
                    0x80 => {
                        assert_eq!(a.len, 56);
                        0
                    }
                    0x2080 => {
                        assert_eq!(a.len, 4);
                        0
                    }
                    0xb2cc => {
                        assert_eq!(a.len, 8);
                        0
                    }
                    0x3e => {
                        // R535 rejects forced big pages even for the 15-word prefix.
                        let n = a.len as usize / 8;
                        // RM can read the entire class even on a short-wire retry.
                        let args = core::slice::from_raw_parts(a.params as *const u64, 16);
                        assert_eq!(args[15], 0);
                        assert!(args[8] >= args[9] && args[9].is_power_of_two());
                        assert!(n == 16 || (d.pre_545_status != 0 && n == 15));
                        let attr = args[3] as u32;
                        d.mem_attrs.push((n * 8, attr));
                        if attr == 0x2b00_0000 {
                            0x40
                        } else if n == 16 {
                            d.pre_545_status
                        } else {
                            d.legacy_status
                        }
                    }
                    _ => panic!("unexpected class"),
                };
                a.status = if a.class == d.fail_class {
                    0x56
                } else if matches!(a.class, 0x80 | 0x2080) {
                    d.handles.alloc(a.object)
                } else {
                    status
                };
            }
            0xc0104629 => {
                let release = &mut *(arg as *mut [u32; 4]);
                if release[2] == counter_ops::DEVICE {
                    assert!(d.closed.is_empty());
                }
                d.handles.free(release[0], release[1], release[2]);
                release[3] = 0;
                d.freed += 1;
            }
            0xc038464e => {
                let m = &mut *(arg as *mut Map);
                m.linear = 0x5000_0000;
                m.status = d.map_status;
                d.mapped += 1;
                if !d.dma_packets.is_empty() {
                    use std::io::{Seek, SeekFrom, Write};
                    use std::os::fd::FromRawFd;
                    let mut f = File::from_raw_fd(m.fd);
                    // Optionally place the prefix at the end of the sparse ring.
                    let (tail, head) = d.dma_packets.split_at(d.packets_before_wrap);
                    for (offset, packets) in [(m.len - 32 * tail.len() as u64, tail), (0, head)] {
                        f.seek(SeekFrom::Start(offset)).unwrap();
                        for pkt in packets {
                            for &w in pkt {
                                f.write_all(&w.to_le_bytes()).unwrap();
                            }
                        }
                    }
                    let _ = f.flush();
                    let _ = f.into_raw_fd();
                }
            }
            0xc020464f => {
                let u = &mut *(arg as *mut Unmap);
                u.status = std::mem::take(&mut d.unmap_error);
                d.unmapped += 1;
            }
            RM_CONTROL => control(&mut *(arg as *mut Control), d),
            _ => panic!("unexpected request 0x{request:x}"),
        });
        // Inject the reply only after control has applied all 29 writes.
        match unit_reply {
            Some((params, Ok(count))) => (*(params as *mut Batch)).count = count,
            Some((_, Err(rc))) => return rc,
            None => {}
        }
        0
    }
    unsafe fn control(c: &mut Control, d: &mut Driver) {
        d.calls.push(c.cmd);
        c.status = 0;
        let p = c.params;
        if d.fail_release == c.cmd {
            d.fail_release = 0;
            c.status = 0x51;
            return;
        }
        match c.cmd {
            0xb0cc0105 => d.stream_freed = false,
            0xb0cc0106 => {
                // FREE_PMA_STREAM is not idempotent.
                if d.stream_freed {
                    c.status = 0x51;
                }
                d.stream_freed = true;
            }
            0x201 => {
                *(p as *mut u32) = 3;
                if d.two_gpus {
                    *(p as *mut u32).add(31) = 4;
                }
            }
            0x21b => {
                let pci = &mut *(p as *mut PciInfo);
                assert!(!d.card_info && d.minors.is_empty());
                assert!(d.probes.is_empty());
                if pci.id == d.pci_error_id {
                    c.status = 0x56;
                    return;
                }
                pci.bus = match pci.id {
                    3 => 42,
                    4 if d.duplicate => 42,
                    4 => 2,
                    _ => panic!("unexpected GPU ID"),
                };
            }
            0x205 => {
                let id = *(p as *const u32);
                assert!(id == 3 || (id == 4 && d.two_gpus));
                if id == 3 {
                    c.status = d.info_error;
                }
                let minor = if d.probe_error == 0 { id + 14 } else { id - 3 };
                if d.card_info {
                    assert_eq!(d.minors, [minor]);
                } else {
                    assert_eq!(d.cuda_reply, Some((33, 0, if id == 3 { 42 } else { 2 })));
                }
                *(p as *mut [u32; 8]) = [id, 0, 0, 0, 0, 0, 0, 0];
            }
            0x20801303 => {
                assert!(c.object == counter_ops::SUB || c.object == 11);
                assert_eq!(c.size, 1028);
                let frame = &mut *(p as *mut FbInfoV2);
                assert_eq!(frame.list_size, 1);
                frame.entries[0].data = match frame.entries[0].index {
                    11 => d.fb_width.unwrap_or(7936),
                    35 => d.lts_count,
                    25 => d.fb_counts[0],
                    26 => d.fbp_mask,
                    4 => d.fb_counts[1],
                    34 => d.fb_counts[2],
                    _ => panic!("unexpected FB index"),
                };
                if d.fb_error {
                    c.status = 0x56;
                }
            }
            0x20801701 => {
                let arch = if d.arch != 0 { d.arch } else { 0x1a0 };
                let imp = if d.impl_id != 0 { d.impl_id } else { 3 };
                *(p as *mut [u32; 4]) = [arch, imp, 0, 0];
            }
            0x20801201 => {
                let a = &*(p as *const [u64; 4]);
                let mt = if d.max_tpc_val != 0 {
                    d.max_tpc_val
                } else {
                    match d.arch {
                        0x180 => 9,
                        0x1b0 => 8,
                        0x140 | 0x160 | 0x170 | 0x190 => 6,
                        _ => 10,
                    }
                };
                *(a[1] as *mut [[u32; 2]; 2]) = [[0x17, mt], [0x20, 2]];
            }
            0x2080122a => {
                (*(p as *mut [u64; 3]))[2] = if d.gpc_mask != 0 { d.gpc_mask } else { 255 }
            }
            0x2080122b => {
                let tm = if d.tpc_mask != 0 {
                    d.tpc_mask
                } else {
                    match d.arch {
                        0x180 => 511,
                        0x1b0 => 255,
                        0x140 | 0x160 | 0x170 | 0x190 => 63,
                        _ => 1023,
                    }
                };
                let tm = if (*(p as *mut [u64; 3]))[2] == 0 && d.first_gpc_mask != 0 {
                    d.first_gpc_mask
                } else {
                    tm
                };
                (*(p as *mut [u64; 3]))[2] |= tm << 32;
            }
            0xb0cc011d => *(p as *mut u8) = 1,
            0xb0cc0115 => {
                assert_eq!(c.size, 124);
                if d.pool_status != 0 {
                    c.status = d.pool_status;
                    return;
                }
                if d.mode == 1 {
                    c.status = 0x56;
                    return;
                }
                let a = &mut *(p as *mut CreditPools);
                a.count = 2;
                a.pools[0] = CreditPool {
                    total: 160,
                    id: 9,
                    kind: 2,
                };
                a.pools[1] = CreditPool {
                    total: if d.mode == 2 { 104 } else { 160 },
                    id: 4,
                    kind: 2,
                };
                if d.extra_pools {
                    a.count = 4;
                    if d.fbp_mapping.is_some() {
                        a.count = 5;
                        a.pools[4] = CreditPool {
                            total: 40,
                            id: 7,
                            kind: 1,
                        };
                    }
                    a.pools[3] = CreditPool {
                        total: d.pool_caps.0,
                        id: 9,
                        kind: 1,
                    };
                    a.pools[2] = CreditPool {
                        total: d.pool_caps.1,
                        id: 0,
                        kind: 3,
                    };
                }
            }
            0xb0cc0116 => {
                assert_eq!(c.size, 194);
                if d.mode == 3 {
                    c.status = 0x24;
                    return;
                }
                let a = &mut *(p as *mut CreditMapping);
                let n = a.count as usize - if d.extra_pools { 2 } else { 0 };
                if d.extra_pools {
                    assert_eq!(a.queries[n], [1, 0, 0xff]);
                    assert_eq!(a.queries[n + 1], [3, 0, 0xff]);
                    a.queries[n][2] = d.fbp_mapping.unwrap_or(9);
                    a.queries[n + 1][2] = 0;
                }
                for (i, q) in a.queries[..n].iter_mut().enumerate() {
                    assert_eq!(q[..2], [2, i as u8]);
                    q[2] = if i < 4 { 9 } else { 4 };
                }
                if d.mode == 4 {
                    a.queries[4][2] = 10;
                }
            }
            0xb0cc010d => {
                c.status = d.total_status;
                *(p as *mut u32) = if d.mode == 1 || d.mode == 3 {
                    160
                } else {
                    d.total
                };
            }
            0xb0cc010e => {
                let a = &mut *(p as *mut Credits);
                c.status = d.set_status;
                a.status = d.set_reply;
                d.credit_requests
                    .push(a.entries[..a.count as usize].to_vec());
                d.credits = a.entries[..a.count as usize].iter().map(|q| q[1]).collect();
            }
            0xb0cc010a => {
                let b = &mut *(p as *mut Batch);
                if let Some((submitted, returned)) = d.batch_reply {
                    if b.count == submitted {
                        b.count = returned;
                        return; // The driver accepted the request but did not apply the writes.
                    }
                }
                let ops = &mut b.ops[..b.count as usize];
                for op in ops.iter_mut() {
                    if op.op == 0 && Some(op.offset) == d.reject_read {
                        op.status = 1;
                    }
                    if op.op == 1 {
                        assert!(
                            !d.disabled_banks
                                .iter()
                                .any(|&b| (b..b + 0x130).contains(&op.offset)),
                            "disabled bank write {:#x}",
                            op.offset
                        );
                    }
                    if op.op == 1
                        && (Some(op.offset) == d.reject_write
                            || Some((op.offset, op.mask)) == d.reject_mux
                            || (Some(op.offset) == d.reject_trigger && op.value == 1)
                            || (d.reject_units && b.count == 29)
                            || (d.reject_muxes && b.mode == 0 && b.count == 1)
                            || (d.reject_disarm
                                && op.offset == 0x18_0b08
                                && op.value == 0
                                && b.count != 29))
                    {
                        op.status = 1;
                    }
                }
                // ALL_OR_NONE validates the entire request before applying any writes.
                if ops.iter().any(|op| op.status != 0) {
                    d.rejected_batches += 1;
                    if b.mode == 0 {
                        return;
                    }
                }
                let activation = b.mode == 0
                    && b.count == 2
                    && ops[0].offset == 0x24aa44
                    && ops[0].value == 1
                    && ops[1].offset == 0x24aafc
                    && ops[1].value == 1;
                if b.mode == 0 && b.count == 29 {
                    d.dma_avail += std::mem::take(&mut d.setup_bytes);
                }
                if activation {
                    d.dma_avail += std::mem::take(&mut d.activation_bytes);
                }
                for op in ops {
                    if activation && d.partial_activation && op.offset == 0x24aafc {
                        b.count = 1;
                        break;
                    }
                    if op.status != 0 {
                        continue;
                    }
                    if op.op == 1 {
                        if op.offset == 0x424304 {
                            for g in 0..8 {
                                for t in 0..10 {
                                    let addr = 0x505304 + g * 0x10000 + t * 0x1000;
                                    let reg = d.registers.entry(addr).or_default();
                                    *reg = (*reg & !op.mask) | op.value;
                                }
                            }
                        }
                        let reg = d.registers.entry(op.offset).or_default();
                        *reg = (*reg & !op.mask) | op.value;
                        d.writes.push((op.offset, op.value));
                    } else {
                        op.value = if b.mode == 0 && b.count == 1 {
                            assert_eq!(op.mask, u32::MAX);
                            d.registers.get(&op.offset).copied().unwrap_or(0)
                        } else {
                            op.offset
                        };
                    }
                }
                if activation && d.truncate_activation {
                    // Commit the write, then lose the completion count.
                    b.count = 0;
                    d.truncate_activation = false;
                }
            }
            0xb0cc0109 => {
                let cur = &mut *(p as *mut Cursor);
                if cur.consumed > 0 {
                    assert!(cur.consumed <= d.dma_avail);
                    d.dma_consumed += cur.consumed;
                    d.dma_avail = d.dma_avail.saturating_sub(cur.consumed);
                    d.dma_avail += std::mem::take(&mut d.arrive_after_ack);
                    d.dma_overflow |= std::mem::take(&mut d.overflow_after_ack);
                    d.ack_error = std::mem::take(&mut d.next_ack_error);
                    if d.refill_packets > 0 {
                        d.refill_packets -= 1;
                        d.dma_avail += 32;
                    }
                }
                if cur.update != 0 {
                    cur.available = d.dma_avail;
                    assert_eq!((cur.update, cur.wait, cur.request), (1, 1, 1));
                    d.cursor_reads += 1;
                    cur.put = d.dma_consumed + d.dma_avail;
                    if d.cursor_reads == d.skew_query {
                        cur.put = d.skew_put.unwrap_or(cur.put + 3);
                    }
                    cur.overflow = u8::from(d.dma_overflow || d.cursor_reads == d.overflow_query);
                }
            }
            _ => {}
        }
    }
    pub unsafe fn rupti_rm_sample(
        _: i32,
        _: u32,
        _: u32,
        now: Option<extern "C" fn() -> u64>,
        time: &mut Sample,
        _: &mut u64,
    ) -> i32 {
        let Some(clock) = now else { return -22 };
        let before = clock();
        DRIVER.with_borrow(|d| {
            assert!(clock() >= before);
            time.gpu = d.gpu_time;
            d.fail_sample
        })
    }
}

static AUTO_ORD0_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

fn assert_stream_unchanged(before: counter_ops::StreamAcc, after: counter_ops::StreamAcc) {
    let counter_ops::StreamAcc {
        get,
        buf_size,
        streaming,
        gen_owned,
        trigger_dirty,
        backlog_dirty,
        tail_pending,
        overflow_seen,
        overflow_remnant,
        overflow_pending,
        has_pending,
        min_ts,
        cur_ts,
        prev_ts,
        lts_clk_khz,
        cur_words,
        cur_sm0_parts,
        tpcs,
        required,
        tick,
    } = before;
    assert_eq!(
        (tpcs, required, tick),
        (after.tpcs, after.required, after.tick)
    );
    assert_eq!(after.get, get);
    assert_eq!(after.buf_size, buf_size);
    assert_eq!(after.streaming, streaming);
    assert_eq!(after.gen_owned, gen_owned);
    assert_eq!(after.trigger_dirty, trigger_dirty);
    assert_eq!(after.backlog_dirty, backlog_dirty);
    assert_eq!(after.tail_pending, tail_pending);
    assert_eq!(after.overflow_seen, overflow_seen);
    assert_eq!(after.overflow_remnant, overflow_remnant);
    assert_eq!(after.overflow_pending, overflow_pending);
    assert_eq!(after.has_pending, has_pending);
    assert_eq!(after.min_ts, min_ts);
    assert_eq!(after.cur_ts, cur_ts);
    assert_eq!(after.prev_ts, prev_ts);
    assert_eq!(after.lts_clk_khz, lts_clk_khz);
    assert_eq!(after.cur_words, cur_words);
    assert_eq!(after.cur_sm0_parts, cur_sm0_parts);
}

#[test]
fn auto_open_and_synthetic_pma_dma_packets() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    let pkt = |hdr: u32, tag: u32, el: u32, e0: u32, e1: u32, e2: u32, e3: u32, seq: u32| {
        [el, (hdr << 24) | (tag << 8), e0, e1, e2, e3, seq, 0]
    };
    let packets = vec![
        // Synthetic decoder coverage includes legacy tags and two SM0 partitions.
        // The periodic planner never requests the legacy SYS, hit or stall tags.
        [0, 0x0e00_ff00, 0, 0, 1, 0, 1_000_000, 0],
        pkt(0x06, 0x1f5, 18_000, 100, 200, 0, 0, 1), // SM0 part 0 (elapsed + warps + co-located active)
        pkt(0x06, 0x1f5, 18_000, 150, 300, 0, 0, 1), // SM0 part 1 -> elapsed=36k, warps=250, active=500
        pkt(0x06, 0x1f6, 0, 10, 20, 30, 40, 1),      // SM1 inst_issued = 100
        pkt(0x06, 0x1f7, 0, 60, 17, 0, 0, 1),        // L1TEX = 77 (acc[7])
        pkt(0x06, 0x1f8, 0, 1, 2, 3, 4, 1),          // Tensor = 10 (acc[1])
        pkt(0x06, 0x1fa, 0, 5, 5, 5, 5, 1),          // long_sb = 20 (acc[15])
        pkt(0x06, 0x1fb, 0, 6, 6, 6, 6, 1),          // wait = 24 (acc[16])
        pkt(0x06, 0x1fc, 0, 7, 7, 7, 7, 1),          // barrier = 28 (acc[17])
        pkt(0x06, 0x1fd, 0, 8, 8, 8, 8, 1),          // short_sb = 32 (acc[18])
        pkt(0x06, 0x1fe, 0, 9, 9, 9, 9, 1),          // math = 36 (acc[19])
        pkt(0x0a, 0x14f, 0, 300, 400, 0, 0, 1), // FBP DRAM (hdr=0x0a!) read=300, write=400, tot=700
        pkt(0x0a, 0x151, 0, 800, 0, 0, 0, 1),   // FBP LTS total = 800 (acc[2])
        pkt(0x0a, 0x152, 0, 150, 0, 0, 0, 1),   // Synthetic LTS hits = 150 (acc[8])
        pkt(0x06, 0x1f4, 0, 130, 140, 110, 120, 1), // SYS PCIe r=130, w=140 (acc[14]), NVL=110/120
        // Sample 2 trigger (ts = 1_100_000 ns, seq = 2) + second interval counts
        [0, 0x0e00_ff00, 0, 0, 2, 0, 1_100_000, 0],
        pkt(0x06, 0x1f5, 36_000, 50, 80, 0, 0, 2),
        pkt(0x06, 0x1f5, 36_000, 75, 120, 0, 0, 2),
        pkt(0x0a, 0x14f, 0, 50, 60, 0, 0, 2),
        // Start at idle, then keep the faster clock through idle and empty packets.
        pkt(0x0a, 0x151, 30_000, 0, 0, 0, 0, 2),
        pkt(0x0a, 0x151, 191_700, 19_000_000, 0, 0, 0, 2),
        pkt(0x0a, 0x151, 191_700, 18_402_000, 0, 0, 0, 2),
        pkt(0x0a, 0x151, 30_000, 0, 0, 0, 0, 2),
        pkt(0x0a, 0x151, 0, 0, 0, 0, 0, 2),
        pkt(0x06, 0x1f3, 0, 10, 20, 99, 100, 2), // PCIe ignores the last two words.
    ];
    let avail = (packets.len() * 32) as u64;
    DRIVER.replace(Driver {
        card_info: true,
        mode: 0,
        extra_pools: true,
        cuda_reply: Some((36, 0, 3_996_000)),
        lts_count: 188,
        dma_packets: packets,
        ..Default::default()
    });
    assert_eq!(counters::rupti_pm_auto_open(0), 0);

    let mut peaks = [u64::MAX; 3];
    assert_eq!(unsafe { counters::rupti_pm_peaks(0, &mut peaks) }, 0);
    let generation = peaks[2];
    assert_ne!(generation, 0);
    // Opening again leaves the same session and its cached topology intact.
    assert_eq!(counters::rupti_pm_auto_open(0), 0);
    assert_eq!(unsafe { counters::rupti_pm_peaks(0, &mut peaks) }, 0);
    assert_eq!(peaks, [7_928_064_000_000, 0, generation]);
    assert_eq!(unsafe { counters::rupti_pm_peaks(16, &mut peaks) }, -22);
    counters::check_fork();

    // Auto-open exposes event counts only through DMA, never as clock snapshots.
    extern "C" fn now_fn() -> u64 {
        1
    }
    let mut snap = counters::FullSnapshot::default();
    assert_eq!(
        unsafe { counters::rupti_pm_snapshot_full(0, Some(now_fn), &mut snap) },
        -95
    );
    assert_eq!(snap.words, [0; 20]);

    // Hardware periodic PMA DMA streaming: start -> drain -> stop -> final drain!
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
    DRIVER.with_borrow_mut(|d| d.dma_avail = avail);
    let mut out = [
        counters::FullSnapshot::default(),
        counters::FullSnapshot::default(),
        counters::FullSnapshot::default(),
    ];
    let mut count = 0usize;
    let mut overflow = 0i32;
    // Fail the consume ioctl once after decoding both triggers and the LTS packets.
    let before = counters::stream_acc();
    DRIVER.with_borrow_mut(|d| d.ack_error = -16);
    assert_eq!(
        unsafe {
            counters::rupti_pm_stream_drain(
                0,
                out.as_mut_ptr(),
                out.len(),
                &mut count,
                &mut overflow,
            )
        },
        -16
    );
    assert_eq!((count, overflow), (0, 0));
    DRIVER.with_borrow(|d| assert_eq!((d.dma_consumed, d.dma_avail), (0, avail)));
    assert_stream_unchanged(before, counters::stream_acc());
    assert_eq!(unsafe { counters::rupti_pm_peaks(0, &mut peaks) }, 0);
    assert_eq!(peaks, [7_928_064_000_000, 0, generation]);
    // Retry the identical packet range. Only the first snapshot is complete.
    assert_eq!(
        unsafe {
            counters::rupti_pm_stream_drain(
                0,
                out.as_mut_ptr(),
                out.len(),
                &mut count,
                &mut overflow,
            )
        },
        0
    );
    assert_eq!(overflow, 0);
    assert_eq!(count, 1); // Sample 1 flushed when Sample 2 trigger arrived
    assert_eq!(out[0].time, 1_000_000);
    assert!(out[0].words.iter().all(|&w| w > 0));
    assert_eq!(out[0].words[0], 500);
    assert_eq!(out[0].words[1], 10);
    assert_eq!(out[0].words[2], 800);
    assert_eq!(out[0].words[3], 700);
    assert_eq!(out[0].words[4], 36_000);
    assert_eq!(out[0].words[5], 100);
    assert_eq!(out[0].words[6], 250);
    assert_eq!(out[0].words[7], 77);
    assert_eq!(out[0].words[8], 150);
    assert_eq!(out[0].words[9], 300);
    assert_eq!(out[0].words[10], 400);
    assert_eq!(out[0].words[11], 110);
    assert_eq!(out[0].words[12], 120);
    assert_eq!(out[0].words[13], 130);
    assert_eq!(out[0].words[14], 140);
    assert_eq!(out[0].words[15], 20);
    assert_eq!(out[0].words[16], 24);
    assert_eq!(out[0].words[17], 28);
    assert_eq!(out[0].words[18], 32);
    assert_eq!(out[0].words[19], 36);
    assert!(out[0].peak_warps > 0);
    // Two PMA_TAG_SM0 partition packets accumulated into words[4] -> reserved == 2.
    assert_eq!(out[0].reserved, 2);
    let snap1 = out[0];

    // Stop flushes the final pending sample (Sample 2) on next drain!
    assert_eq!(counters::rupti_pm_stream_stop(0), 0);
    assert_eq!(
        unsafe {
            counters::rupti_pm_stream_drain(
                0,
                out.as_mut_ptr(),
                out.len(),
                &mut count,
                &mut overflow,
            )
        },
        0
    );
    assert_eq!(count, 1);
    assert_eq!(out[0].time, 1_100_000);
    // Monotonic accumulation of per-interval counters + cumulative elapsed across partitions!
    assert_eq!(out[0].words[0], 700); // 500 + 200
    assert_eq!(out[0].words[3], 810); // 700 + (50 + 60)
    assert_eq!(out[0].words[4], 108_000); // Previous total plus 36_000 per partition
    assert_eq!(out[0].words[6], 375); // 250 + 50 + 75
    assert_eq!(&out[0].words[11..15], &[110, 120, 140, 160]);
    assert_eq!(out[0].reserved, 2);
    // Per-partition GPC/SM clock Hz must divide by sm0_partitions (2):
    // delta[4] = 108_000 - 36_000 = 72_000 cycles across 2 partitions over 100_000 ns -> 360 MHz!
    let mut delta = [0u32; 20];
    for w in 0..20 {
        delta[w] = out[0].words[w].wrapping_sub(snap1.words[w]);
    }
    let (clk_num, clk_den) = eval_metric(
        23,
        &delta,
        out[0].peak_warps,
        out[0].time - snap1.time,
        out[0].reserved,
    );
    assert_eq!((clk_num, clk_den), (72_000_000_000_000, 200_000));

    assert_eq!(
        unsafe { counters::rupti_pm_peaks(0, std::ptr::null_mut()) },
        -22
    );
    assert_eq!(delta[2], 37_402_000);
    let expected = [7_928_064_000_000, 1_081_188_000_000];
    counters::check_busy_peaks(0, expected);
    counters::check_stream_clock(1_000_000, 1_917_000);
    assert_eq!(counters::rupti_pm_detach(0), 0);
    DRIVER.with_borrow_mut(|d| d.dma_overflow = true);
    assert_eq!(
        unsafe {
            counters::rupti_pm_stream_drain(
                0,
                out.as_mut_ptr(),
                out.len(),
                &mut count,
                &mut overflow,
            )
        },
        0
    );
    assert_eq!((count, overflow), (0, 1));
    counters::check_stream_clock(0, 1_917_000);
    assert_eq!(unsafe { counters::rupti_pm_peaks(0, &mut peaks) }, 0);
    assert_eq!(peaks, [expected[0], expected[1], generation]);
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -16);
    DRIVER.with_borrow_mut(|d| d.dma_overflow = false);
    assert_eq!(drain_snapshots(&mut out), (0, 0, 0));
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
    assert_eq!(unsafe { counters::rupti_pm_peaks(0, &mut peaks) }, 0);
    assert_eq!(peaks, [expected[0], 0, generation]);
    counters::check_stream_clock(0, 0);
    assert_eq!(counters::rupti_pm_stream_stop(0), 0);
    assert_eq!(counters::rupti_pm_auto_close(0), 0);
    let d = DRIVER.take();
    assert_eq!((d.lib_opens, d.lib_closes), (1, 1));
    assert_eq!(d.attributes, [50, 33, 34, 18, 18, 36]);
    assert_eq!(
        d.calls.iter().filter(|&&cmd| cmd == FB_GET_INFO_V2).count(),
        6
    );
    assert_eq!(d.opened.len(), d.closed.len());
    assert!(!d.handles.device && !d.handles.subdevice);
    assert_eq!(unsafe { counters::rupti_pm_peaks(0, &mut peaks) }, -19);
    assert_eq!(d.mapped, 1);
    assert_eq!(d.unmapped, 1);
    assert_eq!(d.freed, 1);
    assert_eq!(d.dma_consumed, avail);
    // Multi-domain credits (8 GPC + FBP0 + SYS0 = 10 entries) were programmed!
    assert_eq!(d.credits.len(), 10);
    // Verify periodic period register (0x2b1120 = 10800), GB100 unit muxes, and stop ops!
    assert!(d.writes.contains(&(0x2b1120, 10_800)));
    assert!(d.writes.contains(&(0x2b111c, 0x0010_0106)));
    assert!(d.writes.contains(&(0x0042_440c, 0x3000_6f6f)));
    for write in [
        (0x505304, 0x8080_8281),
        (0x506304, 0x80b1_fe80),
        (0x180a40, 0x0017_1d1c),
        (0x181e50, 0x7464_5444),
        (0x182050, 0x6f5f_4f3f),
        (0x180c50, 0x7978_7776),
        (0x180c40, 0x7d7c_7b7a),
        (0x1c6350, 0x21),
        (0x1c6378, 0),
        (0x9a01e0, 0x561),
        (0xe6e0b4, 0x108),
        (0x24c050, 0x1617),
        (0x24c128, 0x3f3),
    ] {
        assert!(d.writes.contains(&write), "missing GB100 write {write:x?}");
    }
    assert!(!d.writes.iter().any(|&(off, _)| off >= 0x2000000));
}

#[test]
fn auto_close_retries_dma_stop_on_same_generation() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    DRIVER.replace(Driver {
        card_info: true,
        arch: 0x180,
        extra_pools: true,
        ..Default::default()
    });
    let mut peaks = [0; 3];
    assert_eq!(
        unsafe { counters::rupti_pm_auto_open_peaks(0, &mut peaks) },
        0
    );
    assert_eq!(
        counters::rupti_pm_stream_start_gen(0, 100_000, peaks[2], 0),
        0
    );
    let active = counters::stream_state();
    let mut current = peaks;
    for error in [-19, -16, -5] {
        DRIVER.with_borrow_mut(|d| d.batch_error = error as isize);
        let rc = if error == -16 {
            counters::rupti_pm_auto_close(0)
        } else {
            counters::rupti_pm_auto_close_gen(0, peaks[2])
        };
        assert_eq!(rc, error);
        assert_eq!(counters::stream_state(), active);
        assert_eq!(unsafe { counters::rupti_pm_peaks(0, &mut current) }, -16);
        assert_eq!(
            unsafe { counters::rupti_pm_auto_open_peaks(0, &mut current) },
            -16
        );
        assert_eq!(current, peaks);
        DRIVER.with_borrow(|d| assert_eq!(d.unmapped, 0));
    }
    assert_eq!(counters::rupti_pm_auto_close_gen(0, peaks[2]), 0);
    assert_eq!(unsafe { counters::rupti_pm_peaks(0, &mut current) }, -19);
    DRIVER.with_borrow(|d| assert_eq!(d.unmapped, 1));
}

#[test]
fn dma_stop_retries_ioctl_and_register_failures() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    let packets = vec![
        [0, 0x0e00_ff00, 0, 0, 1, 0, 2_000_000, 0],
        [18_000, 0x0601_f500, 400, 0, 0, 0, 1, 0],
    ];
    DRIVER.replace(Driver {
        card_info: true,
        arch: 0x180,
        extra_pools: true,
        dma_packets: packets,
        ..Default::default()
    });
    assert_eq!(counters::rupti_pm_auto_open(0), 0);
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
    DRIVER.with_borrow_mut(|d| d.dma_avail = (d.dma_packets.len() * 32) as u64);
    let active = counters::stream_state();
    DRIVER.with_borrow_mut(|d| d.stop_batches = 0); // Setup also disables both triggers.
    assert!(active.0 && active.1 > 0);
    let mut out = counters::FullSnapshot::default();
    let mut drain = || {
        let (mut count, mut overflow) = (0, 0);
        let rc =
            unsafe { counters::rupti_pm_stream_drain(0, &mut out, 1, &mut count, &mut overflow) };
        assert_eq!(rc, 0);
        count
    };
    let armed = counters::armed_bases();
    let unit = armed[0] + 0x108;
    let before = DRIVER.with_borrow(|d| d.registers.clone());
    assert_ne!(before[&unit], 0);
    assert_eq!(before[&0x24aafc] & 1, 1);
    for (attempt, reject, error) in [(1, None, -16), (2, Some(0x24aafc), -5), (3, Some(unit), -5)] {
        DRIVER.with_borrow_mut(|d| {
            d.batch_error = if attempt == 1 { -16 } else { 0 };
            d.reject_write = reject;
        });
        assert_eq!(counters::rupti_pm_stream_stop(0), error);
        DRIVER.with_borrow(|d| {
            assert_eq!(d.stop_batches, attempt);
            assert_eq!(d.registers, before);
        });
        assert_eq!(counters::stream_state(), active);
        assert_eq!(counters::armed_bases(), armed);
        assert_eq!(drain(), 0); // The pending interval cannot be flushed yet.
    }
    DRIVER.with_borrow_mut(|d| d.reject_write = None);
    assert_eq!(counters::rupti_pm_stream_stop(0), 0);
    assert_eq!(counters::stream_state(), (false, 0));
    assert_eq!(drain(), 1);
    assert_eq!(counters::rupti_pm_stream_stop(0), 0);
    DRIVER.with_borrow(|d| {
        assert_eq!(d.stop_batches, 4);
        assert_eq!(d.registers[&0x24aafc], before[&0x24aafc] & !1);
        assert_eq!(d.registers[&unit], 0);
    });
    assert_eq!(counters::rupti_pm_auto_close(0), 0);
}

#[test]
fn blackwell_trigger_rejection_disarms_every_unit() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    DRIVER.replace(Driver {
        card_info: true,
        arch: 0x1b0,
        impl_id: 2,
        mode: 1,
        ..Default::default()
    });
    assert_eq!(counters::rupti_pm_auto_open(0), 0);
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
    let armed = counters::armed_bases();
    assert!(!armed.is_empty());
    assert_eq!(counters::rupti_pm_stream_stop(0), 0);
    let mut out = counters::FullSnapshot::default();
    let (mut count, mut overflow) = (0, 0);
    assert_eq!(
        unsafe { counters::rupti_pm_stream_drain(0, &mut out, 1, &mut count, &mut overflow) },
        0
    );
    for offset in [0x2b0a24, 0x2b111c] {
        DRIVER.with_borrow_mut(|d| {
            d.reject_trigger = Some(offset);
            d.rejected_batches = 0;
            d.writes.clear();
        });
        assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -5);
        assert_eq!(counters::stream_state(), (false, 0));
        DRIVER.with_borrow(|d| {
            assert_eq!(d.rejected_batches, 1);
            for reg in [0x2b0a24, 0x2b111c] {
                assert_eq!(d.registers[&reg] & 1, 0);
                assert!(!d.writes.contains(&(reg, 1)));
            }
            let disarms: Vec<_> = armed
                .iter()
                .flat_map(|b| [(b + 0x9c, 0), (b + 0x108, 0)])
                .collect();
            assert!(d.writes.windows(disarms.len()).any(|w| w == disarms));
            for (reg, _) in disarms {
                assert_eq!(d.registers[&reg], 0);
            }
        });
    }
    assert_eq!(counters::rupti_pm_auto_close(0), 0);
}

#[test]
fn indeterminate_unit_is_tracked_only_for_cleanup() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for reply in [Ok(28), Ok(125), Err(-16)] {
        DRIVER.replace(Driver {
            card_info: true,
            arch: 0x180,
            extra_pools: true,
            ..Default::default()
        });
        let mut peaks = [0; 3];
        assert_eq!(
            unsafe { counters::rupti_pm_auto_open_peaks(0, &mut peaks) },
            0
        );
        let start = |mask| counters::rupti_pm_stream_start_gen(0, 100_000, peaks[2], mask);
        let base = 0x20_0800;
        DRIVER.with_borrow_mut(|d| {
            d.writes.clear();
            d.committed_program_reply = Some((base + 0x108, reply));
        });
        // The DRAM slot cannot satisfy a requirement even if its writes landed.
        assert_eq!(start(1 << 3), reply.err().unwrap_or(-5) as i32);
        let rollback = DRIVER.with_borrow_mut(|d| {
            assert!(!d.writes.contains(&(0x24aafc, 1)));
            assert_eq!(d.registers[&(base + 0x108)], 0);
            std::mem::take(&mut d.writes)
        });
        assert_eq!(start(0), 0);
        let bases = counters::armed_bases();
        assert!(bases.contains(&base));
        let disarms: Vec<_> = bases
            .iter()
            .flat_map(|b| [(b + 0x9c, 0), (b + 0x108, 0)])
            .collect();
        assert!(rollback
            .windows(2)
            .any(|w| w == [(base + 0x9c, 0), (base + 0x108, 0)]));
        DRIVER.with_borrow(|d| assert_ne!(d.registers[&(base + 0x108)], 0));
        assert_eq!(counters::rupti_pm_stream_stop(0), -16);
        assert_eq!(counters::stream_state(), (true, bases.len()));
        assert_eq!(counters::armed_bases(), bases);
        DRIVER.with_borrow(|d| assert_ne!(d.registers[&(base + 0x108)], 0));
        if reply == Ok(28) {
            assert_eq!(counters::rupti_pm_stream_stop_gen(0, peaks[2]), 0);
            DRIVER.with_borrow(|d| assert_eq!(d.registers[&(base + 0x108)], 0));
        }
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
        DRIVER.with_borrow(|d| {
            assert!(d.writes.windows(disarms.len()).any(|w| w == disarms));
            assert!(disarms.iter().all(|(reg, _)| d.registers[reg] == 0));
        });
    }
}

#[test]
fn all_indeterminate_units_never_enable_triggers() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    DRIVER.replace(Driver {
        card_info: true,
        arch: 0x180,
        extra_pools: true,
        ..Default::default()
    });
    assert_eq!(counters::rupti_pm_auto_open(0), 0);
    DRIVER.with_borrow_mut(|d| {
        d.writes.clear();
        d.committed_program_reply = Some((0, Ok(28)));
        d.reject_disarm = true;
    });
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -5);
    let bases = counters::armed_bases();
    assert_eq!(bases.len(), 7);
    assert!(!counters::stream_acc().trigger_dirty);
    DRIVER.with_borrow_mut(|d| {
        assert!(!d.writes.contains(&(0x24aafc, 1)));
        assert!(bases.iter().all(|b| d.registers[&(b + 0x108)] != 0));
        d.reject_disarm = false;
        d.writes.clear();
    });
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -5);
    assert_eq!(counters::stream_state(), (false, 0));
    let disarms: Vec<_> = bases
        .iter()
        .flat_map(|b| [(b + 0x9c, 0), (b + 0x108, 0)])
        .collect();
    DRIVER.with_borrow(|d| {
        assert!(!d.writes.contains(&(0x24aafc, 1)));
        assert!(
            d.writes.starts_with(&disarms)
                && d.writes
                    .windows(disarms.len())
                    .filter(|w| *w == disarms)
                    .count()
                    == 2
        );
        assert!(bases.iter().all(|b| d.registers[&(b + 0x108)] == 0));
    });
    assert_eq!(counters::rupti_pm_auto_close(0), 0);
}

#[test]
fn failed_activation_records_never_reach_snapshots_or_lts_peaks() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for dirty in [false, true] {
        DRIVER.replace(Driver {
            card_info: true,
            arch: 0x180,
            extra_pools: true,
            lts_count: 16,
            activation_bytes: 96,
            dma_packets: vec![
                [0, 0x0e00_ff00, 0, 0, 1, 0, 1_000_000, 0],
                [0, 0x0e00_ff00, 0, 0, 2, 0, 1_100_000, 0],
                [391_700, 0x0a01_5100, 100, 0, 0, 0, 2, 0],
                [0, 0x0e00_ff00, 0, 0, 3, 0, 1_200_000, 0],
                [0, 0x0e00_ff00, 0, 0, 4, 0, 2_000_000, 0],
                [0, 0x0e00_ff00, 0, 0, 5, 0, 2_100_000, 0],
                [191_700, 0x0a01_5100, 100, 0, 0, 0, 5, 0],
            ],
            ..Default::default()
        });
        assert_eq!(counters::rupti_pm_auto_open(0), 0);
        DRIVER.with_borrow_mut(|d| {
            d.truncate_activation = true;
            d.reject_disarm = dirty;
        });
        let start = || counters::rupti_pm_stream_start(0, 100_000);
        let drain = || {
            let mut out = [counters::FullSnapshot::default(); 4];
            let (mut n, mut ov) = (0, 0);
            let rc = unsafe {
                counters::rupti_pm_stream_drain(0, out.as_mut_ptr(), out.len(), &mut n, &mut ov)
            };
            (rc, n, ov, out[0].time)
        };
        let blocked = || {
            assert!(counters::stream_acc().backlog_dirty);
            assert_eq!(drain(), (-16, 0, 0, 0));
            assert_eq!(counters::stream_acc().lts_clk_khz, 0);
            let mut peaks = [0; 3];
            assert_eq!(unsafe { counters::rupti_pm_peaks(0, &mut peaks) }, 0);
            assert_eq!(peaks[1], 0);
        };
        assert_eq!(start(), -5);
        assert_eq!(counters::stream_acc().trigger_dirty, dirty);
        blocked();
        DRIVER.with_borrow_mut(|d| {
            d.reject_disarm = false;
            d.writes.clear();
            d.fail_query = 1;
        });
        assert_eq!(start(), -5);
        assert!(!counters::stream_acc().trigger_dirty);
        blocked();
        DRIVER.with_borrow_mut(|d| {
            assert_eq!((d.dma_consumed, d.dma_avail), (0, 96));
            assert_eq!(d.shutdowns.len(), 1 + usize::from(dirty));
            d.writes.clear();
            d.ack_error = -16;
        });
        assert_eq!(start(), -16);
        blocked();
        DRIVER.with_borrow_mut(|d| {
            assert_eq!((d.dma_consumed, d.dma_avail), (0, 96));
            d.dma_avail = 99;
            d.arrive_after_ack = 29;
        });
        assert_eq!(start(), -11);
        blocked();
        DRIVER.with_borrow_mut(|d| {
            assert_eq!((d.dma_consumed, d.dma_avail), (96, 32));
            d.fail_query = 2;
        });
        assert_eq!(start(), -5);
        blocked();
        DRIVER.with_borrow_mut(|d| d.dma_overflow = true);
        assert_eq!(start(), -11);
        blocked();
        DRIVER.with_borrow_mut(|d| {
            assert_eq!((d.dma_consumed, d.dma_avail), (128, 0));
            assert!(d.writes.is_empty());
            d.dma_overflow = false;
            d.skew_query = d.cursor_reads + 2;
        });
        assert_eq!(start(), -11);
        blocked();
        DRIVER.with_borrow_mut(|d| {
            assert_eq!((d.dma_consumed, d.dma_avail), (128, 0));
            assert!(d.writes.is_empty());
            assert_eq!(d.cursor_reads, d.skew_query);
        });
        assert_eq!(start(), 0);
        assert!(!counters::stream_acc().backlog_dirty);
        assert_eq!(counters::stream_acc().get, 128);
        DRIVER.with_borrow_mut(|d| d.dma_avail = 96);
        assert_eq!(drain(), (0, 1, 0, 2_000_000));
        assert_eq!(counters::stream_acc().lts_clk_khz, 1_917_000);
        let mut peaks = [0; 3];
        assert_eq!(unsafe { counters::rupti_pm_peaks(0, &mut peaks) }, 0);
        assert_eq!(peaks[1], 16 * 3 * 1_917_000_000); // 16 Hopper slices, 3 sectors per cycle
        assert_eq!(counters::rupti_pm_stream_stop(0), 0);
        assert_eq!(drain(), (0, 1, 0, 2_100_000));
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
    }
}

#[test]
fn indeterminate_activation_retries_trigger_and_units_together() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for retry in ["immediate", "stop", "start", "close"] {
        DRIVER.replace(Driver {
            card_info: true,
            arch: 0x180,
            extra_pools: true,
            ..Default::default()
        });
        assert_eq!(counters::rupti_pm_auto_open(0), 0);
        assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
        let bases = counters::armed_bases();
        assert!(!bases.is_empty());
        let mut expected: Vec<_> = (0..2)
            .map(|i| pm_periodic_stop_write(Variant::Hopper, i).unwrap())
            .collect();
        for base in &bases {
            expected.extend([(base + 0x9c, 0, u32::MAX), (base + 0x108, 0, u32::MAX)]);
        }
        assert_eq!(counters::rupti_pm_stream_stop(0), 0);
        let (mut n, mut ov) = (0, 0);
        let mut snap = counters::FullSnapshot::default();
        assert_eq!(
            unsafe { counters::rupti_pm_stream_drain(0, &mut snap, 1, &mut n, &mut ov) },
            0
        );
        let dirty = retry != "immediate";
        DRIVER.with_borrow_mut(|d| {
            d.shutdowns.clear();
            d.truncate_activation = true;
            d.reject_disarm = dirty;
        });
        assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -5);
        assert_eq!(counters::stream_acc().trigger_dirty, dirty);
        assert_eq!(
            counters::stream_state(),
            (false, if dirty { bases.len() } else { 0 })
        );
        DRIVER.with_borrow(|d| {
            assert_eq!(d.shutdowns, std::slice::from_ref(&expected));
            assert_eq!(d.registers[&0x24aafc] & 1, u32::from(dirty));
        });
        if dirty {
            assert_eq!(counters::rupti_pm_stream_stop(0), -5);
            DRIVER.with_borrow_mut(|d| d.writes.clear());
            assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -5);
            if retry == "close" {
                assert_eq!(counters::rupti_pm_auto_close(0), -5);
            }
            assert!(counters::stream_acc().trigger_dirty);
            assert_eq!(counters::armed_bases(), bases);
            DRIVER.with_borrow_mut(|d| {
                assert!(d.writes.is_empty());
                assert_eq!(
                    d.shutdowns,
                    vec![expected.clone(); 3 + usize::from(retry == "close")]
                );
                d.reject_disarm = false;
            });
            match retry {
                "stop" => assert_eq!(counters::rupti_pm_stream_stop(0), 0),
                "start" => assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0),
                _ => assert_eq!(counters::rupti_pm_auto_close(0), 0),
            }
            DRIVER.with_borrow(|d| {
                assert_eq!(d.shutdowns[3 + usize::from(retry == "close")], expected);
                let shutdown: Vec<_> = expected.iter().map(|&(off, val, _)| (off, val)).collect();
                assert!(d.writes.starts_with(&shutdown));
            });
        }
        if retry != "close" {
            assert!(!counters::stream_acc().trigger_dirty);
            assert_eq!(
                counters::stream_state(),
                if retry == "start" {
                    (true, bases.len())
                } else {
                    (false, 0)
                }
            );
            assert_eq!(counters::rupti_pm_auto_close(0), 0);
        }
    }
}

#[test]
fn overflow_discard_retry_survives_clean_cursor() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    let trigger = |seq| [0, 0x0e00_ff00, 0, 0, seq, 0, seq * 100_000, 0];
    let sm = |seq, active| [18_000, 0x0601_f500, 100, active, 0, 0, seq, 0];
    DRIVER.replace(Driver {
        card_info: true,
        extra_pools: true,
        dma_packets: vec![
            trigger(1),
            trigger(2),
            sm(2, 50),
            trigger(3),
            sm(3, 70),
            trigger(4),
            sm(4, 90),
            trigger(5),
        ],
        ..Default::default()
    });
    assert_eq!(counters::rupti_pm_auto_open(0), 0);
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
    DRIVER.with_borrow_mut(|d| d.dma_avail = 96);
    let drain = || {
        let mut out = [counters::FullSnapshot::default(); 3];
        let (mut n, mut ov) = (0, 0);
        let rc = unsafe {
            counters::rupti_pm_stream_drain(0, out.as_mut_ptr(), out.len(), &mut n, &mut ov)
        };
        ((rc, n, ov), out[0].time, out[0].words[0])
    };
    assert_eq!(drain().0, (0, 1, 0));
    let before = counters::stream_acc();
    assert!(before.has_pending && before.cur_sm0_parts > 0 && before.prev_ts > 0);
    DRIVER.with_borrow_mut(|d| {
        d.dma_overflow = true;
        d.dma_avail = 32;
        d.ack_error = -5;
    });
    assert_eq!(drain().0, (-5, 0, 0));
    let pending = counters::stream_acc();
    assert!(pending.overflow_pending && pending.has_pending && !pending.overflow_seen);
    assert_eq!(
        (
            pending.get,
            pending.tail_pending,
            pending.prev_ts,
            pending.cur_words
        ),
        (
            before.get,
            before.tail_pending,
            before.prev_ts,
            before.cur_words
        )
    );
    DRIVER.with_borrow_mut(|d| {
        assert_eq!(d.dma_consumed, 96);
        d.dma_overflow = false;
        d.dma_avail = 64;
    });
    assert_eq!(drain().0, (0, 0, 1));
    let clean = counters::stream_acc();
    assert!(!clean.overflow_pending && !clean.has_pending);
    assert_eq!(
        (
            clean.get,
            clean.prev_ts,
            clean.cur_words,
            clean.cur_sm0_parts
        ),
        (160, 0, [0; 20], 0)
    );
    DRIVER.with_borrow_mut(|d| {
        assert_eq!((d.dma_consumed, d.dma_avail), (160, 0));
        d.dma_avail = 96;
    });
    assert_eq!(drain(), ((0, 1, 0), 400_000, 90));
    assert_eq!(counters::rupti_pm_auto_close(0), 0);
}

#[test]
fn mismatched_register_counts_block_trigger_and_preserve_disarm_retry() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    DRIVER.replace(Driver {
        card_info: true,
        arch: 0x180,
        extra_pools: true,
        ..Default::default()
    });
    let mut peaks = [0; 3];
    assert_eq!(
        unsafe { counters::rupti_pm_auto_open_peaks(0, &mut peaks) },
        0
    );
    for returned in [0, 28, 30] {
        DRIVER.with_borrow_mut(|d| {
            d.writes.clear();
            d.batch_reply = Some((29, returned));
        });
        assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -5);
        assert_eq!(
            counters::rupti_pm_stream_start_gen(0, 100_000, peaks[2], 1),
            -5
        );
        assert_eq!(counters::stream_state(), (false, 0));
        DRIVER.with_borrow(|d| {
            assert!(d.writes.contains(&(0x24aafc, 0)));
            assert!(!d.writes.contains(&(0x24aafc, 1)));
        });
    }
    DRIVER.with_borrow_mut(|d| d.batch_reply = None);
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
    let armed = counters::armed_bases();
    assert!(!armed.is_empty());
    let submitted = 2 + 2 * armed.len() as u32;
    for returned in [0, submitted - 1, submitted + 1] {
        DRIVER.with_borrow_mut(|d| d.batch_reply = Some((submitted, returned)));
        assert_eq!(counters::rupti_pm_stream_stop(0), -5);
        assert_eq!(counters::stream_state(), (true, armed.len()));
        assert_eq!(counters::armed_bases(), armed);
    }
    DRIVER.with_borrow_mut(|d| d.batch_reply = None);
    assert_eq!(counters::rupti_pm_stream_stop(0), 0);
    assert_eq!(counters::stream_state(), (false, 0));
    DRIVER.with_borrow(|d| {
        assert_eq!(d.registers[&0x24aafc] & 1, 0);
        assert!(armed.iter().all(|base| d.registers[&(base + 0x108)] == 0));
    });
    assert_eq!(counters::rupti_pm_auto_close(0), 0);
}

#[test]
fn no_armed_units_prevents_periodic_trigger() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    DRIVER.replace(Driver {
        card_info: true,
        arch: 0x180,
        extra_pools: true,
        ..Default::default()
    });
    assert_eq!(counters::rupti_pm_auto_open(0), 0);
    DRIVER.with_borrow_mut(|d| {
        d.reject_units = true;
        d.writes.clear();
    });
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -5);
    assert_eq!(counters::stream_state(), (false, 0));
    DRIVER.with_borrow(|d| {
        assert!(d.rejected_batches > 0);
        assert!(d.writes.contains(&(0x24aafc, 0)));
        assert!(!d.writes.contains(&(0x24aa44, 1)));
        assert!(!d.writes.contains(&(0x24aafc, 1)));
    });
    assert_eq!(counters::rupti_pm_auto_close(0), 0);
}

#[test]
fn armed_masks_require_every_packet_contributing_to_each_counter() {
    let tags = [
        PMA_TAG_SM0,
        PMA_TAG_SM1,
        PMA_TAG_SM_L1,
        PMA_TAG_SM_TENSOR,
        PMA_TAG_SM_STALL_LSB,
        PMA_TAG_SM_STALL_WAIT,
        PMA_TAG_SM_STALL_BAR,
        PMA_TAG_SM_STALL_SSB,
        PMA_TAG_SM_STALL_MATH,
        PMA_TAG_FBP,
        PMA_TAG_FBP_LTS,
        PMA_TAG_FBP_LTS_HIT,
        PMA_TAG_SYS,
    ];
    let mut contributors = [0u32; 20];
    for (slot, tag) in tags.into_iter().enumerate() {
        let header = if (9..=11).contains(&slot) { 0x0a } else { 0x06 };
        let packet = decode_pma_packet(&[1, (header << 24) | (tag << 8), 1, 1, 1, 1, 0, 0]);
        let mut words = [0; 20];
        assert!(pma_record_apply(&mut words, &packet));
        for (bits, word) in contributors.iter_mut().zip(words) {
            if word != 0 {
                *bits |= 1 << slot;
            }
        }
    }
    assert!(contributors.iter().all(|&bits| bits != 0));
    for units in 0..(1 << tags.len()) {
        let mut expected = 0;
        for (counter, &needed) in contributors.iter().enumerate() {
            if matches!(counter, 8 | 11 | 12 | 15..=19) {
                continue;
            }
            if units & needed == needed {
                expected |= 1 << counter;
            }
        }
        assert_eq!(pmm_armed_counter_mask(units), expected, "units {units:#x}");
    }
    assert_eq!(pmm_armed_counter_mask(0x1fff), 0x66ff);
}

#[test]
fn required_programming_errors_survive_rollback() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for (offset, required, optional, error) in [
        (0x9a01e0, 3, 0, -16), // DRAM broadcast mux
        (0x180508, 3, 0, -16), // DRAM unit
        (0x9a01e0, 3, 0, -11),
        (0x180508, 3, 0, -11),
        (0x9a01e0, 3, 0, -5),
        (0x180508, 3, 0, -5),
        (0x9a01e0, 3, 0, -95), // Register rejection after a successful ioctl
        (0x180508, 3, 0, -95),
        (0x9a01e0, 9, 0, -11),
        (0x505304, 5, 3, -19), // TPC unicast mux
    ] {
        DRIVER.replace(Driver {
            card_info: true,
            arch: 0x1b0,
            impl_id: 2,
            mode: 1,
            ..Default::default()
        });
        let mut peaks = [0; 3];
        assert_eq!(
            unsafe { counters::rupti_pm_auto_open_peaks(0, &mut peaks) },
            0
        );
        let start = |mask| counters::rupti_pm_stream_start_gen(0, 100_000, peaks[2], mask);
        DRIVER.with_borrow_mut(|d| d.program_error = Some((0, -16)));
        assert_eq!(start(0), -16);
        assert_eq!(start(1 << required), -16);
        DRIVER.with_borrow_mut(|d| {
            d.program_error = (error != -95).then_some((offset, error));
            d.reject_write = (error == -95).then_some(offset);
            d.writes.clear();
        });
        assert_eq!(
            start((1 << required) | (1 << optional)),
            error as i32,
            "{offset:#x}"
        );
        assert_eq!(counters::stream_state(), (false, 0));
        assert!(!counters::stream_acc().tail_pending);
        let rollback = DRIVER.with_borrow_mut(|d| std::mem::take(&mut d.writes));
        assert_eq!(start(1 << optional), 0);
        let armed = counters::armed_bases();
        assert!(!armed.is_empty());
        if required == 3 {
            let sm = pmm_stream_unit(Variant::Gb202, 0, 0, 0).unwrap().0;
            assert!(armed.contains(&sm));
            assert!(!rollback.contains(&(0x2b111c, 1)));
        }
        assert!(rollback
            .windows(2)
            .any(|w| w == [(armed[0] + 0x9c, 0), (armed[0] + 0x108, 0)]));
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
    }
}

#[test]
fn required_programming_errors_prefer_retry_then_first_ioctl() {
    let mut errors = [SlotFailure::none(); 13];
    for (a, b, expected) in [
        (-5, -95, -5),
        (-11, -95, -11),
        (-5, -11, -11),
        (-95, -19, -95),
        (-11, -16, -11),
        (-16, -11, -16),
    ] {
        for (first, second) in [(0, 9), (9, 0)] {
            errors[first] = SlotFailure {
                rc: a,
                seq: 1,
                ioctl: true,
            };
            errors[second] = SlotFailure {
                rc: b,
                seq: 2,
                ioctl: true,
            };
            assert_eq!(pmm_programming_error(9, 0x1dfe, &errors, -95), expected);
            errors[first] = SlotFailure {
                rc: -95,
                seq: 1,
                ioctl: false,
            };
            assert_eq!(pmm_programming_error(9, 0x1dfe, &errors, -95), b);
        }
    }
}

#[test]
fn mux_and_unit_failures_follow_batch_order_and_preserve_ioctl_origin() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    DRIVER.replace(Driver {
        card_info: true,
        arch: 0x1b0,
        impl_id: 2,
        mode: 1,
        ..Default::default()
    });
    let mut peaks = [0; 3];
    assert_eq!(
        unsafe { counters::rupti_pm_auto_open_peaks(0, &mut peaks) },
        0
    );
    let start = |mask| counters::rupti_pm_stream_start_gen(0, 100_000, peaks[2], mask);
    let sm = pmm_stream_unit(Variant::Gb202, 0, 0, 0).unwrap().0;
    DRIVER.with_borrow_mut(|d| {
        d.program_error = Some((0x9a01e0, -13));
        d.unit_error = Some((sm + 0x108, -5));
    });
    assert_eq!(start(9), -13);
    assert_eq!(start(1), -5);
    DRIVER.with_borrow_mut(|d| {
        d.program_error = None;
        d.unit_error = Some((0, -95));
    });
    assert_eq!(start(0), -95);
    DRIVER.with_borrow_mut(|d| {
        d.unit_error = None;
        d.reject_units = true;
    });
    assert_eq!(start(0), -5);
    assert_eq!(counters::rupti_pm_auto_close(0), 0);
}

#[test]
fn stopped_partial_tail_waits_for_complete_packets() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    DRIVER.replace(Driver {
        card_info: true,
        extra_pools: true,
        dma_packets: vec![
            [0, 0x0e00_ff00, 0, 0, 1, 0, 1_000_000, 0],
            [0, 0x0e00_ff00, 0, 0, 2, 0, 1_100_000, 0],
        ],
        ..Default::default()
    });
    assert_eq!(counters::rupti_pm_auto_open(0), 0);
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
    assert_eq!(counters::rupti_pm_stream_stop(0), 0);
    let drain = |available| {
        DRIVER.with_borrow_mut(|d| d.dma_avail = available);
        let mut out = [counters::FullSnapshot::default(); 3];
        let (mut count, mut overflow) = (0, 0);
        let rc = unsafe {
            counters::rupti_pm_stream_drain(
                0,
                out.as_mut_ptr(),
                out.len(),
                &mut count,
                &mut overflow,
            )
        };
        (rc, count, overflow, out[0].time, out[1].time)
    };
    for bytes in [1, 31, 33, 33] {
        assert_eq!(drain(bytes), (-11, 0, 0, 0, 0));
        DRIVER.with_borrow(|d| assert_eq!((d.dma_consumed, d.dma_avail), (0, bytes)));
        let acc = counters::stream_acc();
        assert!(acc.tail_pending && !acc.has_pending && acc.get == 0);
        assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -16);
    }
    assert_eq!(drain(64), (0, 2, 0, 1_000_000, 1_100_000));
    DRIVER.with_borrow(|d| assert_eq!((d.dma_consumed, d.dma_avail), (64, 0)));
    assert!(counters::stream_acc().tail_pending);
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -16);
    assert_eq!(drain(0), (0, 0, 0, 0, 0));
    assert!(!counters::stream_acc().tail_pending);
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
    assert_eq!(counters::rupti_pm_auto_close(0), 0);
}

fn drain_snapshots(out: &mut [counters::FullSnapshot]) -> (i32, usize, i32) {
    let (mut n, mut ov) = (0, 0);
    let rc =
        unsafe { counters::rupti_pm_stream_drain(0, out.as_mut_ptr(), out.len(), &mut n, &mut ov) };
    (rc, n, ov)
}

fn stopped_channel(mut driver: Driver) {
    let available = std::mem::take(&mut driver.dma_avail);
    let overflow = std::mem::take(&mut driver.dma_overflow);
    let skew = std::mem::take(&mut driver.skew_query);
    let put = driver.skew_put.take();
    let fail = std::mem::take(&mut driver.fail_query);
    DRIVER.replace(Driver {
        card_info: true,
        arch: 0x180,
        extra_pools: true,
        lts_count: 16,
        ..driver
    });
    assert_eq!(counters::rupti_pm_auto_open(0), 0);
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
    DRIVER.with_borrow_mut(|d| {
        assert_eq!(d.cursor_reads, 4);
        d.dma_avail = available;
        d.dma_overflow = overflow;
        d.skew_query = d.cursor_reads + skew;
        d.skew_put = put;
        d.fail_query = fail;
    });
    assert_eq!(counters::rupti_pm_stream_stop(0), 0);
}

fn trigger(seq: u32) -> [u32; 8] {
    [0, 0x0e00_ff00, 0, 0, seq, 0, seq * 100_000, 0]
}

fn drain_generation(generation: u64, out: &mut [counters::FullSnapshot]) -> (i32, usize, i32) {
    let (mut n, mut ov) = (0, 0);
    let rc = unsafe {
        counters::rupti_pm_stream_drain_gen(
            0,
            generation,
            out.as_mut_ptr(),
            out.len(),
            &mut n,
            &mut ov,
            std::ptr::null_mut(),
        )
    };
    (rc, n, ov)
}

#[test]
fn zero_capacity_never_confirms_a_stopped_tail() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    stopped_channel(Driver::default());
    let mut peaks = [0; 3];
    assert_eq!(unsafe { counters::rupti_pm_peaks(0, &mut peaks) }, 0);
    let mut out = [counters::FullSnapshot::default()];
    for checked in [false, true] {
        let probe = || {
            if checked {
                drain_generation(peaks[2], &mut [])
            } else {
                drain_snapshots(&mut [])
            }
        };
        assert_eq!(probe(), (0, 0, 0));
        assert!(counters::stream_acc().tail_pending);
        assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -16);
        assert_eq!(drain_snapshots(&mut out), (0, 0, 0));
        assert_eq!(probe(), (0, 0, 0));
        assert!(!counters::stream_acc().tail_pending);
        assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
        assert_eq!(counters::rupti_pm_stream_stop(0), 0);
    }
    assert_eq!(counters::rupti_pm_auto_close(0), 0);
}

#[test]
fn generation_owner_excludes_unchecked_controls_until_close() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for overflow in [false, true] {
        DRIVER.replace(Driver {
            card_info: true,
            arch: 0x180,
            extra_pools: true,
            lts_count: 16,
            dma_packets: vec![trigger(1), trigger(2), trigger(3)],
            ..Default::default()
        });
        let mut peaks = [0; 3];
        assert_eq!(
            unsafe { counters::rupti_pm_auto_open_peaks(0, &mut peaks) },
            0
        );
        let generation = peaks[2];
        let start = || counters::rupti_pm_stream_start_gen(0, 100_000, generation, 0);
        let blocked = || {
            let io = || {
                DRIVER.with_borrow(|d| {
                    (
                        d.calls.len(),
                        d.cursor_reads,
                        d.writes.len(),
                        d.dma_consumed,
                    )
                })
            };
            let before = io();
            let state = counters::stream_state();
            let mut buf = [counters::FullSnapshot::default()];
            for cap in [0, 1] {
                assert_eq!(drain_snapshots(&mut buf[..cap]), (-16, 0, 0));
            }
            assert_eq!(counters::rupti_pm_stream_stop(0), -16);
            assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -16);
            assert_eq!(io(), before);
            assert_eq!(counters::stream_state(), state);
            assert!(counters::stream_acc().gen_owned);
        };
        assert_eq!(start(), 0);
        DRIVER.with_borrow_mut(|d| d.dma_avail = if overflow { 64 } else { 0 });
        blocked();
        let mut buf = [counters::FullSnapshot::default(); 2];
        if overflow {
            assert_eq!(drain_generation(generation, &mut buf[..1]), (0, 1, 0));
            assert_eq!(buf[0].time, 100_000);
        }
        assert_eq!(counters::rupti_pm_stream_stop_gen(0, generation), 0);
        blocked();
        if overflow {
            assert_eq!(drain_generation(generation, &mut buf), (0, 1, 0));
            assert_eq!(buf[0].time, 200_000);
            blocked();
            DRIVER.with_borrow_mut(|d| d.dma_overflow = true);
            for _ in 0..2 {
                assert_eq!(drain_generation(generation, &mut []), (0, 0, 1));
                assert!(counters::stream_acc().tail_pending);
                blocked();
            }
        }
        assert_eq!(
            drain_generation(generation, &mut buf),
            (0, 0, i32::from(overflow))
        );
        let acc = counters::stream_acc();
        assert!(!acc.tail_pending);
        assert_eq!(acc.backlog_dirty, overflow);
        blocked();
        if !overflow {
            // Three triggers arrive after the checked empty confirmation.
            DRIVER.with_borrow_mut(|d| d.dma_avail = 96);
            assert_eq!(drain_generation(generation, &mut buf[..1]), (0, 1, 0));
            assert_eq!(buf[0].time, 100_000);
            let acc = counters::stream_acc();
            assert!(acc.gen_owned && acc.tail_pending && acc.has_pending);
            blocked();
            assert_eq!(start(), -16);
            assert_eq!(drain_generation(generation, &mut buf), (0, 2, 0));
            assert_eq!((buf[0].time, buf[1].time), (200_000, 300_000));
            assert_eq!(drain_generation(generation, &mut []), (0, 0, 0));
            assert!(counters::stream_acc().tail_pending);
            blocked();
            assert_eq!(drain_generation(generation, &mut buf), (0, 0, 0));
            blocked();
        }
        DRIVER.with_borrow_mut(|d| d.dma_overflow = false);
        assert_eq!(start(), 0);
        blocked();
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
        DRIVER.replace(Driver {
            card_info: true,
            arch: 0x180,
            extra_pools: true,
            ..Default::default()
        });
        assert_eq!(counters::rupti_pm_auto_open(0), 0);
        assert_eq!(start(), -19);
        assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
    }
}

fn restart_fixture(packets: Vec<[u32; 8]>) -> u64 {
    DRIVER.replace(Driver {
        card_info: true,
        arch: 0x180,
        extra_pools: true,
        lts_count: 16,
        dma_packets: packets,
        ..Default::default()
    });
    let mut peaks = [0; 3];
    assert_eq!(
        unsafe { counters::rupti_pm_auto_open_peaks(0, &mut peaks) },
        0
    );
    let generation = peaks[2];
    assert_eq!(
        counters::rupti_pm_stream_start_gen(0, 100_000, generation, 0),
        0
    );
    assert_eq!(counters::stream_acc().min_ts, 100);
    generation
}

fn current_lts() -> u64 {
    let mut peaks = [0; 3];
    assert_eq!(unsafe { counters::rupti_pm_peaks(0, &mut peaks) }, 0);
    peaks[1]
}

#[test]
fn restart_discards_setup_dma_and_filters_inflight_triggers_and_orphans() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for inflight in [false, true] {
        let generation = restart_fixture(vec![
            trigger(1),
            trigger(2),
            [391_700, 0x0a01_5100, 100, 0, 0, 0, 2, 0],
            trigger(3),
            trigger(20),
            trigger(21),
            [191_700, 0x0a01_5100, 100, 0, 0, 0, 21, 0],
        ]);
        let mut out = [counters::FullSnapshot::default(); 4];
        assert_eq!(counters::rupti_pm_stream_stop_gen(0, generation), 0);
        assert_eq!(drain_generation(generation, &mut out), (0, 0, 0));
        DRIVER.with_borrow_mut(|d| {
            if inflight {
                d.gpu_time = 1_500_000;
                d.activation_bytes = 128;
            } else {
                d.setup_bytes = 128;
            }
        });
        assert_eq!(
            counters::rupti_pm_stream_start_gen(0, 100_000, generation, 0),
            0
        );
        assert_eq!(
            counters::stream_acc().min_ts,
            if inflight { 1_500_000 } else { 100 }
        );
        if inflight {
            assert_dma_cursor(0, 128);
        } else {
            assert_dma_cursor(128, 0);
        }
        assert_eq!(drain_generation(generation, &mut out), (0, 0, 0));
        assert_dma_cursor(128, 0);
        let acc = counters::stream_acc();
        assert!(!acc.has_pending);
        assert_eq!((acc.prev_ts, acc.cur_ts, acc.lts_clk_khz), (0, 0, 0));
        assert_eq!(acc.cur_words, [0; 20]);
        assert_eq!(current_lts(), 0);
        DRIVER.with_borrow_mut(|d| d.dma_avail = 96);
        assert_eq!(drain_generation(generation, &mut out), (0, 1, 0));
        assert_eq!(out.map(|s| s.time), [2_000_000, 0, 0, 0]);
        assert_eq!(out[0].words, [0; 20]);
        assert_eq!(current_lts(), 92_016_000_000);
        assert_dma_cursor(224, 0);
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
    }
}

#[test]
fn late_stopped_trigger_preserves_cumulative_counters_and_lts_peak() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    let collect = |initial| {
        stopped_channel(Driver {
            dma_avail: initial,
            arrive_after_ack: if initial == 128 { 32 } else { 0 },
            dma_packets: vec![
                trigger(1),
                [18_000, 0x0601_f500, 100, 150, 0, 0, 1, 0],
                [191_700, 0x0a01_5100, 200, 0, 0, 0, 1, 0],
                trigger(2),
                [191_700, 0x0a01_5100, 50, 0, 0, 0, 2, 0],
                trigger(3),
                [391_700, 0x0a01_5100, 100, 0, 0, 0, 3, 0],
            ],
            ..Default::default()
        });
        let mut out = [counters::FullSnapshot::default(); 3];
        if initial == 96 {
            assert_eq!(drain_snapshots(&mut out), (0, 1, 0));
            assert!(!counters::stream_acc().has_pending);
            assert_eq!(current_lts(), 0);
            DRIVER.with_borrow_mut(|d| d.dma_avail = 64);
            assert_eq!(drain_snapshots(&mut out[1..]), (0, 1, 0));
        } else {
            assert_eq!(drain_snapshots(&mut out), (0, 2, 0));
        }
        assert_eq!(out.map(|s| s.time), [100_000, 200_000, 0]);
        assert_eq!((out[0].words[4], out[1].words[4]), (18_000, 18_000));
        assert_eq!((out[0].words[0], out[1].words[0]), (150, 150));
        assert_eq!(out[1].words[2].checked_sub(out[0].words[2]), Some(50));
        let peak = current_lts();
        assert_eq!(peak, 92_016_000_000);
        assert_eq!(counters::stream_acc().prev_ts, 100_000);

        DRIVER.with_borrow_mut(|d| d.dma_overflow = true);
        assert_eq!(drain_snapshots(&mut out[2..]), (0, 0, 1));
        let gap = counters::stream_acc();
        assert_eq!((gap.prev_ts, gap.cur_ts), (0, 0));
        DRIVER.with_borrow_mut(|d| {
            d.dma_overflow = false;
            d.dma_avail = 64;
        });
        assert_eq!(drain_snapshots(&mut out[2..]), (0, 1, 0));
        assert_eq!((counters::stream_acc().prev_ts, out[2].time), (0, 300_000));
        assert_eq!(current_lts(), peak);
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
        (
            out.map(|s| (s.time, s.words, s.reserved, s.peak_warps)),
            peak,
        )
    };
    let single = collect(160);
    assert_eq!(single, collect(96));
    assert_eq!(single, collect(128));
}

#[test]
fn delayed_counter_after_stopped_flush_reports_overflow() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    let lts = [191_700, 0x0a01_5100, 50, 0, 0, 0, 2, 0];
    // Include a following trigger both within the span and across the ring boundary.
    for (initial, late, wrap) in [
        (128, 32, false),
        (96, 32, false),
        (128, 64, false),
        (128, 64, true),
    ] {
        let mut out = [counters::FullSnapshot::default(); 3];
        stopped_channel(Driver {
            dma_avail: initial,
            dma_packets: vec![
                trigger(1),
                [18_000, 0x0601_f500, 100, 150, 0, 0, 1, 0],
                [191_700, 0x0a01_5100, 200, 0, 0, 0, 1, 0],
                trigger(2),
                lts,
                trigger(3),
            ],
            packets_before_wrap: if wrap { 5 } else { 0 },
            ..Default::default()
        });
        let mut start = 0;
        if wrap {
            start = counters::stream_acc().buf_size - 160;
            DRIVER.with_borrow_mut(|d| {
                d.dma_overflow = true;
                d.dma_avail = start;
            });
            assert_eq!(drain_snapshots(&mut out), (0, 0, 1));
            DRIVER.with_borrow_mut(|d| {
                d.dma_overflow = false;
                d.dma_avail = initial;
            });
        }
        if initial == 96 {
            assert_eq!(drain_snapshots(&mut out), (0, 1, 0));
            DRIVER.with_borrow_mut(|d| d.dma_avail = 32);
            assert_eq!(drain_snapshots(&mut out[1..]), (0, 1, 0));
        } else {
            assert_eq!(drain_snapshots(&mut out), (0, 2, 0));
        }
        assert_eq!((out[0].time, out[1].time), (100_000, 200_000));
        assert_eq!(out[1].words[2], 200);
        assert_dma_cursor(start + 128, 0);
        let flushed = counters::stream_acc();
        assert!(!flushed.has_pending && !flushed.overflow_seen);
        assert_eq!((flushed.prev_ts, flushed.cur_ts), (100_000, 200_000));
        let reads = DRIVER.with_borrow_mut(|d| {
            d.dma_avail = late;
            d.cursor_reads
        });
        assert_eq!(drain_snapshots(&mut out), (-11, 0, 0));
        DRIVER.with_borrow(|d| assert_eq!(d.cursor_reads, reads + 1));
        assert_dma_cursor(start + 160, late - 32);
        let pending = counters::stream_acc();
        assert!(pending.overflow_pending && pending.tail_pending && !pending.has_pending);
        assert_eq!(pending.overflow_seen, flushed.overflow_seen);
        assert_eq!(pending.cur_ts, flushed.cur_ts);
        assert_eq!(pending.cur_words, flushed.cur_words);
        assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -16);
        assert_eq!(drain_snapshots(&mut out), (0, 0, 1));
        assert_dma_cursor(start + 128 + late, 0);
        let gap = counters::stream_acc();
        assert!(gap.overflow_seen && gap.tail_pending && !gap.overflow_pending);
        assert_eq!((gap.prev_ts, gap.cur_ts, gap.cur_words), (0, 0, [0; 20]));
        assert_eq!(drain_snapshots(&mut out), (0, 0, 0));
        assert!(!counters::stream_acc().tail_pending);
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
    }

    // Before the first valid trigger and immediately after a gap, no
    // published interval can own this packet.
    for gap in [false, true] {
        let mut out = [counters::FullSnapshot::default(); 1];
        stopped_channel(Driver {
            dma_avail: 32,
            dma_packets: vec![if gap { trigger(1) } else { trigger(0) }, lts],
            ..Default::default()
        });
        if gap {
            assert_eq!(drain_snapshots(&mut out), (0, 1, 0));
            assert_eq!(counters::stream_acc().cur_ts, 100_000);
            DRIVER.with_borrow_mut(|d| d.dma_overflow = true);
            assert_eq!(drain_snapshots(&mut out), (0, 0, 1));
        } else {
            assert!(counters::stream_acc().min_ts > 0);
            assert_eq!(drain_snapshots(&mut out), (0, 0, 0));
        }
        DRIVER.with_borrow_mut(|d| {
            d.dma_overflow = false;
            d.dma_avail = 32;
        });
        assert_eq!(drain_snapshots(&mut out), (0, 0, 0));
        assert_dma_cursor(64, 0);
        let acc = counters::stream_acc();
        assert!(!acc.has_pending && !acc.overflow_pending && !acc.tail_pending);
        assert_eq!((acc.cur_ts, acc.cur_words), (0, [0; 20]));
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
    }
}

#[test]
fn failed_activation_stays_dirty_across_failed_restart() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    let generation = restart_fixture(vec![
        trigger(10),
        trigger(11),
        [191_700, 0x0a01_5100, 100, 0, 0, 0, 11, 0],
        trigger(20),
        trigger(21),
        [391_700, 0x0a01_5100, 100, 0, 0, 0, 21, 0],
    ]);
    let start = || counters::rupti_pm_stream_start_gen(0, 100_000, generation, 0);
    let mut out = [counters::FullSnapshot::default(); 4];
    DRIVER.with_borrow_mut(|d| d.dma_avail = 96);
    assert_eq!(counters::rupti_pm_stream_stop_gen(0, generation), 0);
    assert_eq!(drain_generation(generation, &mut out), (0, 2, 0));
    assert_eq!(drain_generation(generation, &mut out), (0, 0, 0));
    assert_eq!(current_lts(), 92_016_000_000);

    DRIVER.with_borrow_mut(|d| {
        d.writes.clear();
        d.gpu_time = 1_500_000;
        d.truncate_activation = true;
    });
    assert_eq!(start(), -5);
    let dirty = counters::stream_acc();
    assert!(dirty.backlog_dirty && !dirty.trigger_dirty);
    assert_eq!((dirty.min_ts, dirty.lts_clk_khz), (100, 1_917_000));
    assert!(counters::armed_bases().is_empty());
    let reads = DRIVER.with_borrow_mut(|d| {
        assert!(d.writes.contains(&(0x24aafc, 1)));
        d.writes.clear();
        d.fail_sample = -5;
        d.cursor_reads
    });
    assert_eq!(start(), -5);
    DRIVER.with_borrow(|d| {
        assert_eq!(d.cursor_reads, reads + 4);
        assert!(!d.writes.contains(&(0x24aafc, 1)));
    });
    assert_stream_unchanged(dirty, counters::stream_acc());
    DRIVER.with_borrow_mut(|d| d.dma_avail = 96);
    assert_eq!(drain_generation(generation, &mut out), (-16, 0, 0));
    assert_dma_cursor(96, 96);
    assert_eq!(current_lts(), 92_016_000_000);

    DRIVER.with_borrow_mut(|d| {
        d.fail_sample = 0;
        d.gpu_time = 3_000_000;
    });
    assert_eq!(start(), 0);
    let fresh = counters::stream_acc();
    assert!(!fresh.backlog_dirty);
    assert_eq!(
        (fresh.min_ts, fresh.cur_ts, fresh.prev_ts),
        (3_000_000, 0, 0)
    );
    assert_eq!(fresh.cur_words, [0; 20]);
    assert_eq!(current_lts(), 0);
    assert_dma_cursor(192, 0);
    assert_eq!(counters::rupti_pm_auto_close(0), 0);
}

#[test]
fn failed_restart_after_discard_or_cursor_move_blocks_drain() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for stale in [false, true] {
        let generation = restart_fixture(vec![trigger(1)]);
        let mut out = [counters::FullSnapshot::default(); 1];
        assert_eq!(counters::rupti_pm_stream_stop_gen(0, generation), 0);
        assert_eq!(drain_generation(generation, &mut out), (0, 0, 0));
        // A full ring consumes stale bytes without changing GET modulo its size.
        let consumed = if stale {
            counters::stream_acc().buf_size
        } else {
            32
        };
        DRIVER.with_borrow_mut(|d| {
            if stale {
                d.dma_avail = consumed;
            } else {
                d.dma_consumed = 32;
            }
            d.fail_sample = -5;
        });
        assert_eq!(
            counters::rupti_pm_stream_start_gen(0, 100_000, generation, 1),
            -5
        );
        assert_dma_cursor(consumed, 0);
        assert!(counters::stream_acc().backlog_dirty);
        assert_eq!(drain_generation(generation, &mut out), (-16, 0, 0));
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
    }
}

#[test]
fn stopped_confirmation_rejects_inconsistent_aligned_put() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    assert!(!counter_ops::cursor_matches_get(0, 0, 0, 31));
    assert!(counter_ops::cursor_matches_get(u64::MAX, 33, 33, u64::MAX));
    stopped_channel(Driver {
        dma_avail: 96,
        skew_query: 2,
        skew_put: Some(128),
        dma_packets: vec![
            trigger(1),
            [18_000, 0x0601_f500, 100, 150, 0, 0, 1, 0],
            [191_700, 0x0a01_5100, 200, 0, 0, 0, 1, 0],
            [191_700, 0x0a01_5100, 50, 0, 0, 0, 1, 0],
            trigger(2),
            [191_700, 0x0a01_5100, 75, 0, 0, 0, 2, 0],
        ],
        ..Default::default()
    });
    let mut out = [counters::FullSnapshot::default(); 3];
    assert_eq!(drain_snapshots(&mut out), (-11, 0, 0));
    assert_dma_cursor(96, 0);
    let pending = counters::stream_acc();
    assert!(pending.has_pending && pending.tail_pending);
    assert_eq!(pending.cur_words[2], 200);
    DRIVER.with_borrow_mut(|d| d.skew_query = d.cursor_reads + 1);
    assert_eq!(drain_snapshots(&mut out), (-11, 0, 0));
    assert_stream_unchanged(pending, counters::stream_acc());
    assert_eq!(out[0].time, 0);
    DRIVER.with_borrow_mut(|d| d.dma_avail = 96);
    assert_eq!(drain_snapshots(&mut out), (0, 2, 0));
    assert_eq!(out.map(|s| s.time), [100_000, 200_000, 0]);
    assert_eq!((out[0].words[0], out[0].words[2]), (150, 250));
    assert_eq!(out[1].words[2].checked_sub(out[0].words[2]), Some(75));
    assert_eq!(current_lts(), 92_016_000_000);
    assert_eq!(drain_snapshots(&mut out), (0, 0, 0));
    assert!(!counters::stream_acc().tail_pending);

    // An inconsistent read must also re-arm a previously confirmed empty tail.
    DRIVER.with_borrow_mut(|d| {
        d.skew_query = d.cursor_reads + 1;
        d.skew_put = Some(224);
    });
    assert_eq!(drain_snapshots(&mut out), (-11, 0, 0));
    assert!(counters::stream_acc().tail_pending);
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -16);
    assert_eq!(drain_snapshots(&mut out), (0, 0, 0));
    assert!(!counters::stream_acc().tail_pending);
    assert_eq!(counters::rupti_pm_auto_close(0), 0);
}

#[test]
fn failed_restart_retains_peak_and_floor_through_empty_checked_drain() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    let generation = restart_fixture(vec![
        trigger(20),
        trigger(21),
        [191_700, 0x0a01_5100, 100, 0, 0, 0, 21, 0],
    ]);
    let mut out = [counters::FullSnapshot::default(); 4];
    DRIVER.with_borrow_mut(|d| d.dma_avail = 96);
    assert_eq!(drain_generation(generation, &mut out), (0, 1, 0));
    assert_eq!(counters::rupti_pm_stream_stop_gen(0, generation), 0);
    assert_eq!(drain_generation(generation, &mut out), (0, 1, 0));
    assert_eq!(drain_generation(generation, &mut out), (0, 0, 0));
    let start = || counters::rupti_pm_stream_start_gen(0, 100_000, generation, 0);
    let before = counters::stream_acc();
    for fault in ["setup", "sample", "rollback"] {
        DRIVER.with_borrow_mut(|d| {
            d.writes.clear();
            d.gpu_time = 3_000_000;
            d.batch_error = if fault == "setup" { -16 } else { 0 };
            d.fail_sample = if matches!(fault, "sample" | "rollback") {
                -5
            } else {
                0
            };
            d.reject_disarm = fault == "rollback";
        });
        assert_eq!(start(), if fault == "setup" { -16 } else { -5 });
        let acc = counters::stream_acc();
        assert_eq!((acc.min_ts, acc.lts_clk_khz), (100, 1_917_000));
        assert_eq!(current_lts(), 92_016_000_000);
        assert_eq!(counters::armed_bases().is_empty(), fault != "rollback");
        DRIVER.with_borrow(|d| {
            assert!(!d.writes.contains(&(0x24aafc, 1)));
            if fault == "sample" {
                assert!(d.writes.contains(&(0x18_0b08, 0)));
            }
        });
        assert_stream_unchanged(before, acc);
        let (mut n, mut ov, mut peak) = (1, 1, 0);
        assert_eq!(
            unsafe {
                counters::rupti_pm_stream_drain_gen(
                    0,
                    generation,
                    out.as_mut_ptr(),
                    out.len(),
                    &mut n,
                    &mut ov,
                    &mut peak,
                )
            },
            0
        );
        assert_eq!((n, ov, peak), (0, 0, 92_016_000_000));
        assert_eq!(counters::stream_acc().lts_clk_khz, 1_917_000);
        assert_eq!(current_lts(), 92_016_000_000);
    }
    // A failed second discard blocks drains but must preserve both clock values.
    DRIVER.with_borrow_mut(|d| {
        d.fail_sample = 0;
        d.reject_disarm = false;
        d.fail_query = 4;
    });
    assert_eq!(start(), -5);
    let acc = counters::stream_acc();
    assert_eq!((acc.min_ts, acc.lts_clk_khz), (100, 1_917_000));
    assert!(acc.backlog_dirty);
    assert_eq!(drain_generation(generation, &mut out), (-16, 0, 0));
    assert_eq!(current_lts(), 92_016_000_000);
    assert_eq!(start(), 0);
    assert_eq!(counters::stream_acc().min_ts, 3_000_000);
    assert_eq!(current_lts(), 0);
    assert_eq!(counters::rupti_pm_auto_close(0), 0);
}

#[test]
fn aligned_put_skew_and_failed_start_queries_never_enable_triggers() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for query in 1..=4 {
        for overflow in [false, true] {
            let generation = restart_fixture(vec![]);
            let mut out = [counters::FullSnapshot::default()];
            let start = || counters::rupti_pm_stream_start_gen(0, 100_000, generation, 1);
            assert_eq!(counters::rupti_pm_stream_stop_gen(0, generation), 0);
            assert_eq!(drain_generation(generation, &mut out), (0, 0, 0));
            DRIVER.with_borrow_mut(|d| {
                d.writes.clear();
                d.skew_query = d.cursor_reads + 1;
                d.skew_put = Some(64);
            });
            assert_eq!(start(), -11);
            DRIVER.with_borrow_mut(|d| {
                assert_eq!(d.cursor_reads, d.skew_query + 1);
                assert!(d.writes.is_empty());
                d.fail_query = query;
                d.fail_query_overflow = overflow;
            });
            assert_eq!(start(), -5);
            assert_eq!(counters::stream_state(), (false, 0));
            assert!(counters::stream_acc().backlog_dirty);
            assert_eq!(drain_generation(generation, &mut out), (-16, 0, 0));
            DRIVER.with_borrow(|d| {
                assert_eq!(d.writes.is_empty(), query <= 2);
                assert!(!d.writes.contains(&(0x24aafc, 1)));
                if query > 2 {
                    assert!(d.writes.contains(&(0x18_0b08, 0)));
                }
            });
            assert_eq!(start(), 0);
            assert!(!counters::stream_acc().backlog_dirty);
            assert_eq!(counters::rupti_pm_auto_close(0), 0);
        }
    }
}

#[test]
fn consume_only_overflow_defers_gap_without_flushing_a_stopped_tail() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for stopped in [false, true] {
        for packets in [1, 2] {
            for failure in [false, true] {
                let generation = restart_fixture(vec![trigger(1), trigger(2)]);
                let mut out = [counters::FullSnapshot::default(); 4];
                if stopped {
                    assert_eq!(counters::rupti_pm_stream_stop_gen(0, generation), 0);
                    assert_eq!(drain_generation(generation, &mut out), (0, 0, 0));
                    assert!(!counters::stream_acc().tail_pending);
                }
                let reads = DRIVER.with_borrow_mut(|d| {
                    d.dma_avail = packets * 32;
                    d.ack_overflow = true;
                    if failure {
                        d.ack_error = -5;
                    }
                    d.cursor_reads
                });
                let expected = if failure {
                    (-5, 0, 0)
                } else if packets == 1 {
                    (-11, 0, 0)
                } else {
                    (0, 1, 0)
                };
                assert_eq!(drain_generation(generation, &mut out), expected);
                DRIVER.with_borrow(|d| assert_eq!(d.cursor_reads, reads + 1));
                let acc = counters::stream_acc();
                assert!(acc.overflow_pending && acc.tail_pending);
                assert_eq!(acc.has_pending, !failure);
                if expected.1 > 0 {
                    assert_eq!(out[0].time, 100_000);
                }
                assert_eq!(drain_generation(generation, &mut out), (0, 0, 1));
                let recovered = counters::stream_acc();
                assert!(!recovered.overflow_pending && !recovered.has_pending);
                assert_eq!(recovered.min_ts, 100);
                assert_dma_cursor(packets * 32, 0);
                assert_eq!(counters::rupti_pm_auto_close(0), 0);
            }
        }
    }
}

#[test]
fn stopped_zero_output_ack_gap_keeps_previous_overflow_retry() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    stopped_channel(Driver {
        dma_overflow: true,
        dma_packets: vec![trigger(1)],
        ..Default::default()
    });
    let mut out = [counters::FullSnapshot::default(); 2];
    assert_eq!(drain_snapshots(&mut out), (0, 0, 1));
    DRIVER.with_borrow_mut(|d| {
        d.dma_overflow = false;
        d.dma_avail = 32;
        d.ack_overflow = true;
    });
    assert_eq!(drain_snapshots(&mut out), (-11, 0, 0));
    let retry = counters::stream_acc();
    assert!(retry.overflow_seen && retry.overflow_pending && retry.tail_pending);
    // Even a new loss on the final discard is covered by the dirty backlog.
    DRIVER.with_borrow_mut(|d| {
        d.dma_avail = 32;
        d.ack_overflow = true;
    });
    assert_eq!(drain_snapshots(&mut out), (0, 0, 1));
    assert_dma_cursor(64, 0);
    DRIVER.with_borrow(|d| assert!(!d.ack_overflow));
    let terminal = counters::stream_acc();
    assert!(terminal.backlog_dirty && !terminal.tail_pending && !terminal.overflow_pending);
    assert_eq!(terminal.min_ts, 100);
    assert_eq!(counters::rupti_pm_auto_close(0), 0);
}

#[test]
fn floor_survives_live_overflow_and_accepts_equal_timestamp() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    let generation = restart_fixture(vec![
        trigger(14),
        [50, 0x0a01_f500, 10, 20, 30, 40, 14, 0],
        trigger(15),
        trigger(14),
        trigger(16),
    ]);
    let mut out = [counters::FullSnapshot::default(); 3];
    assert_eq!(counters::rupti_pm_stream_stop_gen(0, generation), 0);
    assert_eq!(drain_generation(generation, &mut out), (0, 0, 0));
    DRIVER.with_borrow_mut(|d| d.gpu_time = 1_500_000);
    assert_eq!(
        counters::rupti_pm_stream_start_gen(0, 100_000, generation, 0),
        0
    );
    DRIVER.with_borrow_mut(|d| d.dma_overflow = true);
    assert_eq!(drain_generation(generation, &mut out), (0, 0, 1));
    assert_eq!(counters::stream_acc().min_ts, 1_500_000);
    DRIVER.with_borrow_mut(|d| {
        d.dma_overflow = false;
        d.dma_avail = 64;
    });
    assert_eq!(drain_generation(generation, &mut out), (0, 0, 0));
    let acc = counters::stream_acc();
    assert!(!acc.has_pending);
    assert_eq!((acc.cur_words, acc.cur_sm0_parts), ([0; 20], 0));
    DRIVER.with_borrow_mut(|d| d.dma_avail = 96);
    assert_eq!(drain_generation(generation, &mut out), (0, 1, 0));
    assert_eq!(out[0].time, 1_500_000);
    assert_eq!(out[0].words, [0; 20]);
    let acc = counters::stream_acc();
    assert_eq!((acc.prev_ts, acc.cur_ts), (1_500_000, 1_600_000));
    assert_eq!(counters::rupti_pm_auto_close(0), 0);
}

#[test]
fn cursor_error_and_overflow_discard_ack_preserve_transient_overflow() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for query in [1, 2] {
        stopped_channel(Driver {
            fail_query: query,
            fail_query_overflow: true,
            dma_packets: vec![trigger(1), trigger(2)],
            dma_avail: 32,
            ..Default::default()
        });
        let mut out = [counters::FullSnapshot::default(); 4];
        assert_eq!(drain_snapshots(&mut out), (-5, 0, 0));
        assert!(counters::stream_acc().overflow_pending);
        DRIVER.with_borrow_mut(|d| {
            d.dma_avail += 32;
            d.ack_overflow = true;
        });
        assert_eq!(drain_snapshots(&mut out), (0, 0, 1));
        assert!(counters::stream_acc().overflow_pending);
        assert_eq!(drain_snapshots(&mut out), (0, 0, 1));
        let terminal = counters::stream_acc();
        assert!(terminal.backlog_dirty && !terminal.overflow_pending);
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
    }
}

#[test]
fn late_stopped_packets_discarded_before_checked_restart() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    DRIVER.replace(Driver {
        card_info: true,
        arch: 0x180,
        extra_pools: true,
        lts_count: 16,
        dma_packets: vec![
            trigger(1),
            trigger(2),
            [391_700, 0x0a01_5100, 100, 0, 0, 0, 2, 0],
            trigger(3),
            trigger(20),
            trigger(21),
            [191_700, 0x0a01_5100, 100, 0, 0, 0, 21, 0],
        ],
        ..Default::default()
    });
    let mut peaks = [0; 3];
    assert_eq!(
        unsafe { counters::rupti_pm_auto_open_peaks(0, &mut peaks) },
        0
    );
    let generation = peaks[2];
    let start = || counters::rupti_pm_stream_start_gen(0, 100_000, generation, 0);
    let stop = || counters::rupti_pm_stream_stop_gen(0, generation);
    let drain = || {
        let mut out = [counters::FullSnapshot::default(); 4];
        let (mut count, mut overflow, mut peak) = (0, 0, u64::MAX);
        let rc = unsafe {
            counters::rupti_pm_stream_drain_gen(
                0,
                generation,
                out.as_mut_ptr(),
                out.len(),
                &mut count,
                &mut overflow,
                &mut peak,
            )
        };
        (rc, count, overflow, out.map(|s| s.time), peak)
    };
    let io = || {
        DRIVER.with_borrow(|d| {
            (
                d.calls.len(),
                d.cursor_reads,
                d.writes.len(),
                d.dma_consumed,
                d.dma_avail,
            )
        })
    };
    let blocked = || {
        let acc = counters::stream_acc();
        assert!(acc.gen_owned && acc.backlog_dirty && !acc.streaming);
        let before = io();
        assert_eq!(drain(), (-16, 0, 0, [0; 4], u64::MAX));
        assert_eq!(io(), before);
    };
    assert_eq!(start(), 0);
    assert_eq!(stop(), 0);
    assert_eq!(drain(), (0, 0, 0, [0; 4], 0));
    let acc = counters::stream_acc();
    assert!(!acc.tail_pending && !acc.streaming && !acc.backlog_dirty);

    DRIVER.with_borrow_mut(|d| {
        d.dma_avail = 128;
        d.ack_error = -16;
        d.writes.clear();
    });
    let before = io();
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -16);
    assert_eq!(io(), before);
    assert_eq!(start(), -16);
    assert_dma_cursor(0, 128);
    blocked();
    DRIVER.with_borrow_mut(|d| {
        assert!(d.writes.is_empty());
        assert_eq!(d.ack_error, 0);
        d.overflow_after_ack = true;
    });
    assert_eq!(start(), -11);
    blocked();
    DRIVER.with_borrow_mut(|d| {
        assert!(d.writes.is_empty());
        assert_eq!((d.dma_consumed, d.dma_avail), (128, 0));
        d.dma_overflow = false;
    });
    assert_eq!(start(), 0);
    assert_dma_cursor(128, 0);
    let acc = counters::stream_acc();
    assert!(acc.gen_owned && !acc.backlog_dirty && !acc.has_pending);
    assert_eq!((acc.prev_ts, acc.cur_ts, acc.lts_clk_khz), (0, 0, 0));
    assert_eq!(unsafe { counters::rupti_pm_peaks(0, &mut peaks) }, 0);
    assert_eq!(peaks[1], 0);
    assert_eq!(drain(), (0, 0, 0, [0; 4], 0));

    DRIVER.with_borrow_mut(|d| d.dma_avail = 96);
    let fresh = 16 * 3 * 1_917_000_000;
    assert_eq!(drain(), (0, 1, 0, [2_000_000, 0, 0, 0], fresh));
    assert_eq!(stop(), 0);
    assert_eq!(drain(), (0, 1, 0, [2_100_000, 0, 0, 0], fresh));
    assert_eq!(drain(), (0, 0, 0, [0; 4], fresh));
    assert_dma_cursor(224, 0);
    assert!(!counters::stream_acc().backlog_dirty);

    // The first read can clear a hardware overflow latch before confirmation fails.
    DRIVER.with_borrow_mut(|d| {
        d.dma_overflow = true;
        d.fail_query = 2;
        d.writes.clear();
    });
    assert_eq!(start(), -5);
    DRIVER.with_borrow_mut(|d| {
        assert!(d.writes.is_empty());
        d.dma_overflow = false;
    });
    blocked();
    assert_eq!(start(), 0);
    assert!(!counters::stream_acc().backlog_dirty);
    assert_dma_cursor(224, 0);
    assert_eq!(drain(), (0, 0, 0, [0; 4], 0));
    assert_eq!(stop(), 0);
    assert_eq!(drain(), (0, 0, 0, [0; 4], 0));

    // Isolate the confirming read: no prior overflow or acknowledgement.
    DRIVER.with_borrow_mut(|d| {
        d.writes.clear();
        d.skew_query = d.cursor_reads + 2;
    });
    assert_eq!(start(), -11);
    assert!(!counters::stream_acc().backlog_dirty);
    DRIVER.with_borrow_mut(|d| {
        assert_eq!(d.cursor_reads, d.skew_query);
        d.overflow_query = d.cursor_reads + 2;
    });
    assert_eq!(start(), -11);
    blocked();
    DRIVER.with_borrow(|d| {
        assert_eq!(d.cursor_reads, d.overflow_query);
        assert!(d.writes.is_empty());
    });
    assert_eq!(start(), 0);
    assert_dma_cursor(224, 0);
    assert_eq!(drain(), (0, 0, 0, [0; 4], 0));
    assert_eq!(counters::rupti_pm_auto_close(0), 0);
}

#[test]
fn late_stopped_packets_rearm_restart_guard() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for fault in [
        "empty_output",
        "full",
        "partial",
        "ack",
        "query",
        "gap",
        "gap_ack",
        "skew",
    ] {
        stopped_channel(Driver {
            dma_packets: vec![trigger(1), trigger(2), trigger(3)],
            ..Default::default()
        });
        let mut out = [counters::FullSnapshot::default(); 3];
        assert_eq!(drain_snapshots(&mut out), (0, 0, 0));
        assert!(!counters::stream_acc().tail_pending);
        let gap = matches!(fault, "gap" | "gap_ack" | "skew");
        DRIVER.with_borrow_mut(|d| {
            d.dma_avail = if fault == "partial" { 31 } else { 96 };
            d.dma_overflow = gap;
            match fault {
                "ack" | "gap_ack" => d.ack_error = -5,
                "query" => d.fail_query = 1,
                "skew" => d.skew_query = d.cursor_reads + 1,
                _ => {}
            }
        });
        let (cap, expected) = match fault {
            "empty_output" => (0, (0, 0, 0)),
            "full" => (1, (0, 1, 0)),
            "partial" => (3, (-11, 0, 0)),
            "gap" => (3, (0, 0, 1)),
            "skew" => (3, (-71, 0, 0)),
            _ => (3, (-5, 0, 0)),
        };
        assert_eq!(drain_snapshots(&mut out[..cap]), expected, "{fault}");
        assert!(counters::stream_acc().tail_pending, "{fault}");
        assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -16);
        DRIVER.with_borrow_mut(|d| {
            d.dma_overflow = false;
            if fault == "partial" {
                d.dma_avail = 96;
            }
        });
        if gap {
            if fault != "gap" {
                assert_eq!(drain_snapshots(&mut out), (0, 0, 1));
            }
            assert!(counters::stream_acc().overflow_seen);
        } else {
            let n = expected.1;
            assert_eq!(drain_snapshots(&mut out[n..]), (0, 3 - n, 0));
            assert_eq!(out.map(|s| s.time), [100_000, 200_000, 300_000]);
        }
        assert!(counters::stream_acc().tail_pending);
        assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -16);
        assert_eq!(drain_snapshots(&mut out), (0, 0, 0));
        assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
    }
}

#[test]
fn stopped_confirmation_merges_late_counters_and_replays_rejected_pass() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for reject in [false, true] {
        let sm = |seq, active| [18_000, 0x0601_f500, 100, active, 0, 0, seq, 0];
        let lts = [191_700, 0x0a01_5100, 100, 0, 0, 0, 2, 0];
        stopped_channel(Driver {
            dma_avail: 96,
            dma_packets: vec![
                trigger(1),
                trigger(2),
                sm(2, 100),
                lts,
                trigger(3),
                sm(3, 250),
            ],
            arrive_after_ack: 96,
            next_ack_error: if reject { -5 } else { 0 },
            ..Default::default()
        });
        let mut out = [counters::FullSnapshot::default(); 4];
        if reject {
            assert_eq!(drain_snapshots(&mut out), (0, 1, 0));
            assert_dma_cursor(96, 96);
            let acc = counters::stream_acc();
            assert!(acc.tail_pending && acc.has_pending);
            assert_eq!(
                (
                    acc.cur_ts,
                    acc.cur_words[0],
                    acc.cur_words[2],
                    acc.lts_clk_khz
                ),
                (200_000, 100, 0, 0)
            );
            assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -16);
            assert_eq!(drain_snapshots(&mut out[1..]), (0, 2, 0));
        } else {
            assert_eq!(drain_snapshots(&mut out), (0, 3, 0));
        }
        assert_eq!(out.map(|s| s.time), [100_000, 200_000, 300_000, 0]);
        assert_eq!(
            (out[1].words[0], out[1].words[2], out[2].words[0]),
            (100, 100, 350)
        );
        assert_dma_cursor(192, 0);
        let acc = counters::stream_acc();
        assert!(!acc.has_pending && acc.tail_pending);
        assert_eq!(acc.lts_clk_khz, 1_917_000);
        let mut peaks = [0; 3];
        assert_eq!(unsafe { counters::rupti_pm_peaks(0, &mut peaks) }, 0);
        assert_eq!(peaks[1], 16 * 3 * 1_917_000_000);
        assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -16);
        assert_eq!(
            counters::rupti_pm_stream_start_gen(0, 100_000, peaks[2], 1),
            -16
        );
        assert_eq!(drain_snapshots(&mut out), (0, 0, 0));
        assert!(!counters::stream_acc().tail_pending);
        assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
    }
}

#[test]
fn stopped_confirmation_failures_keep_the_unconfirmed_tail() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for (emitted, late_arrival) in [(0, false), (1, false), (0, true), (1, true)] {
        for fault in ["query", "overflow", "partial", "limit", "ack"] {
            let mut packets = vec![trigger(1)];
            if emitted == 1 {
                packets.push(trigger(2));
            }
            let initial = packets.len() as u64 * 32;
            packets.extend([[0; 8]; 16]);
            let late = match fault {
                "partial" => 3,
                "ack" => 32,
                _ => 0,
            };
            stopped_channel(Driver {
                dma_avail: 0,
                dma_packets: packets,
                arrive_after_ack: late,
                overflow_after_ack: fault == "overflow",
                next_ack_error: if fault == "ack" { -5 } else { 0 },
                refill_packets: if fault == "limit" { 16 } else { 0 },
                ..Default::default()
            });
            let mut out = [counters::FullSnapshot::default(); 4];
            if late_arrival {
                assert_eq!(drain_snapshots(&mut out), (0, 0, 0));
                assert!(!counters::stream_acc().tail_pending);
            }
            DRIVER.with_borrow_mut(|d| {
                d.dma_avail = initial;
                if fault == "query" {
                    d.fail_query = 2;
                }
            });
            let err = if matches!(fault, "query" | "ack") {
                -5
            } else {
                -11
            };
            assert_eq!(
                drain_snapshots(&mut out),
                (if emitted == 0 { err } else { 0 }, emitted, 0),
                "{fault}"
            );
            if emitted == 1 {
                assert_eq!(out[0].time, 100_000);
            }
            if fault == "limit" {
                assert_dma_cursor(initial + 15 * 32, 32);
            } else {
                assert_dma_cursor(initial, late);
            }
            let acc = counters::stream_acc();
            assert!(acc.has_pending && acc.tail_pending);
            assert_eq!(acc.cur_ts, (emitted as u64 + 1) * 100_000);
            assert_eq!(acc.overflow_pending, fault == "overflow");
            assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -16);
            assert!(counters::stream_acc().has_pending);
            assert_eq!(counters::stream_acc().cur_ts, acc.cur_ts);
            if fault == "overflow" {
                DRIVER.with_borrow_mut(|d| d.dma_overflow = false);
                assert_eq!(drain_snapshots(&mut out), (0, 0, 1));
                assert!(counters::stream_acc().tail_pending);
                assert_eq!(drain_snapshots(&mut out), (0, 0, 0));
            } else {
                if fault == "partial" {
                    DRIVER.with_borrow_mut(|d| d.dma_avail += 29);
                }
                assert_eq!(drain_snapshots(&mut out), (0, 1, 0));
                assert_eq!(out[0].time, acc.cur_ts);
                assert!(counters::stream_acc().tail_pending);
                assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -16);
                assert_eq!(drain_snapshots(&mut out), (0, 0, 0));
            }
            assert!(!counters::stream_acc().tail_pending);
            assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
            assert_eq!(counters::rupti_pm_auto_close(0), 0);
        }
    }
}

fn assert_dma_cursor(consumed: u64, available: u64) {
    let acc = counters::stream_acc();
    DRIVER.with_borrow(|d| {
        assert_eq!((d.dma_consumed, d.dma_avail), (consumed, available));
        assert_eq!(d.dma_consumed & 31, 0);
        assert_eq!(acc.get, d.dma_consumed % acc.buf_size);
    });
}

#[test]
fn live_overflow_remnant_survives_stop_until_completion_or_cleanup() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for completes in [false, true] {
        DRIVER.replace(Driver {
            card_info: true,
            extra_pools: true,
            dma_packets: vec![[0; 8], [0; 8], trigger(1)],
            ..Default::default()
        });
        assert_eq!(counters::rupti_pm_auto_open(0), 0);
        assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
        DRIVER.with_borrow_mut(|d| {
            d.dma_avail = 67;
            d.dma_overflow = true;
        });
        let mut out = [counters::FullSnapshot::default(); 3];
        assert_eq!(drain_snapshots(&mut out), (0, 0, 1));
        assert_dma_cursor(64, 3);
        let live = counters::stream_acc();
        assert!(live.overflow_remnant && !live.overflow_seen);
        assert_eq!(counters::rupti_pm_stream_stop(0), 0);
        DRIVER.with_borrow_mut(|d| d.dma_overflow = false);
        assert_eq!(drain_snapshots(&mut out), (0, 0, 1));
        let first = counters::stream_acc();
        assert!(first.overflow_remnant && first.overflow_seen && first.tail_pending);
        assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -16);
        if completes {
            DRIVER.with_borrow_mut(|d| d.dma_avail += 29);
            assert_eq!(drain_snapshots(&mut out), (0, 1, 0));
            assert_eq!(out[0].time, 100_000);
            assert_eq!(drain_snapshots(&mut out), (0, 0, 0));
        } else {
            assert_eq!(drain_snapshots(&mut out), (0, 0, 1));
            assert_dma_cursor(64, 3);
            assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -11);
            DRIVER.with_borrow_mut(|d| d.dma_avail += 29);
        }
        let done = counters::stream_acc();
        assert!(!done.overflow_remnant && !done.overflow_seen && !done.tail_pending);
        assert_eq!(done.backlog_dirty, !completes);
        assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
        assert_dma_cursor(96, 0);
        let clean = counters::stream_acc();
        assert!(!clean.backlog_dirty && !clean.overflow_remnant);
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
    }
}

#[test]
fn stopped_gap_never_discards_late_complete_packets_with_a_new_suffix() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for suffix in [0, 3] {
        stopped_channel(Driver {
            dma_avail: 64 + suffix,
            dma_overflow: true,
            dma_packets: vec![[0; 8], [0; 8], trigger(1), trigger(2), trigger(3)],
            ..Default::default()
        });
        let mut out = [counters::FullSnapshot::default(); 4];
        assert_eq!(drain_snapshots(&mut out), (0, 0, 1));
        assert_eq!(counters::stream_acc().overflow_remnant, suffix != 0);
        DRIVER.with_borrow_mut(|d| {
            d.dma_overflow = false;
            d.dma_avail = 67;
        });
        assert_eq!(drain_snapshots(&mut out), (0, 1, 0));
        assert_dma_cursor(128, 3);
        let acc = counters::stream_acc();
        assert!(acc.has_pending && acc.tail_pending && !acc.overflow_seen && !acc.overflow_remnant);
        assert_eq!((out[0].time, acc.cur_ts), (100_000, 200_000));
        assert_eq!(drain_snapshots(&mut out[1..]), (-11, 0, 0));
        assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -16);
        DRIVER.with_borrow_mut(|d| d.dma_avail += 29);
        assert_eq!(drain_snapshots(&mut out[1..]), (0, 2, 0));
        assert_eq!(out.map(|s| s.time), [100_000, 200_000, 300_000, 0]);
        assert_eq!(drain_snapshots(&mut out), (0, 0, 0));
        assert_dma_cursor(160, 0);
        assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
    }
}

#[test]
fn stopped_overflow_retry_survives_zero_output_confirmation_error() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    stopped_channel(Driver {
        dma_overflow: true,
        dma_packets: vec![trigger(1)],
        ..Default::default()
    });
    let mut out = [counters::FullSnapshot::default(); 2];
    assert_eq!(drain_snapshots(&mut out), (0, 0, 1));
    DRIVER.with_borrow_mut(|d| {
        d.dma_overflow = false;
        d.dma_avail = 32;
        d.fail_query = 2;
    });
    assert_eq!(drain_snapshots(&mut out), (-5, 0, 0));
    assert_dma_cursor(32, 0);
    let retry = counters::stream_acc();
    assert!(retry.overflow_seen && retry.tail_pending && retry.has_pending);
    DRIVER.with_borrow_mut(|d| d.dma_overflow = true);
    assert_eq!(drain_snapshots(&mut out), (0, 0, 1));
    let done = counters::stream_acc();
    assert!(done.backlog_dirty && !done.tail_pending && !done.overflow_seen && !done.has_pending);
    DRIVER.with_borrow_mut(|d| d.dma_overflow = false);
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
    assert_eq!(counters::rupti_pm_auto_close(0), 0);
}

#[test]
fn skewed_stopped_remnant_retries_without_inventing_an_overflow() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for (hardware, available) in [(false, 64), (false, 3), (true, 64)] {
        stopped_channel(Driver {
            dma_avail: 67,
            dma_overflow: true,
            dma_packets: vec![[0; 8], [0; 8], trigger(1), trigger(2)],
            skew_query: 2,
            skew_put: Some(6),
            ..Default::default()
        });
        let mut out = [counters::FullSnapshot::default(); 3];
        assert_eq!(drain_snapshots(&mut out), (0, 0, 1));
        assert_dma_cursor(64, 3);
        let first = counters::stream_acc();
        assert!(first.overflow_remnant && first.overflow_seen && !first.overflow_pending);
        DRIVER.with_borrow_mut(|d| d.dma_overflow = hardware);
        assert_eq!(drain_snapshots(&mut out), (-71, 0, 0));
        assert_dma_cursor(64, 3);
        let skew = counters::stream_acc();
        assert!(skew.overflow_remnant && skew.overflow_seen && skew.tail_pending);
        assert_eq!(skew.overflow_pending, hardware);
        DRIVER.with_borrow_mut(|d| {
            d.dma_overflow = false;
            d.dma_avail = available;
        });
        if !hardware && available == 64 {
            assert_eq!(drain_snapshots(&mut out), (0, 2, 0));
            assert_eq!(out.map(|s| s.time), [100_000, 200_000, 0]);
            assert_dma_cursor(128, 0);
            assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -16);
            assert_eq!(drain_snapshots(&mut out), (0, 0, 0));
        } else {
            assert_eq!(drain_snapshots(&mut out), (0, 0, 1));
            assert_dma_cursor(64 + (available & !31), available & 31);
            assert!(counters::stream_acc().backlog_dirty);
        }
        assert!(!counters::stream_acc().tail_pending);
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
    }
}

#[test]
fn skewed_overflow_rejects_before_ack_and_retries_after_flag_clears() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    stopped_channel(Driver {
        dma_avail: 67,
        dma_overflow: true,
        skew_query: 1,
        ..Default::default()
    });
    let mut out = [counters::FullSnapshot::default(); 2];
    assert_eq!(drain_snapshots(&mut out), (-71, 0, 0));
    assert_dma_cursor(0, 67);
    let acc = counters::stream_acc();
    assert!(acc.overflow_pending && !acc.overflow_seen && acc.tail_pending);
    DRIVER.with_borrow_mut(|d| d.dma_overflow = false);
    assert_eq!(drain_snapshots(&mut out), (0, 0, 1));
    assert_dma_cursor(64, 3);
    let retry = counters::stream_acc();
    assert!(retry.overflow_seen && retry.overflow_remnant && !retry.overflow_pending);
    assert_eq!(counters::rupti_pm_auto_close(0), 0);
}

#[test]
fn stopped_confirmation_wraps_then_appends_a_second_pass() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    stopped_channel(Driver {
        dma_overflow: true,
        dma_packets: vec![trigger(1), trigger(2), trigger(3)],
        ..Default::default()
    });
    // Discard up to the final (zero-filled) packet in the real mapped ring.
    let size = counters::stream_acc().buf_size;
    DRIVER.with_borrow_mut(|d| d.dma_avail = size - 32);
    let mut out = [counters::FullSnapshot::default(); 4];
    assert_eq!(drain_snapshots(&mut out), (0, 0, 1));
    assert_dma_cursor(size - 32, 0);
    DRIVER.with_borrow_mut(|d| {
        d.dma_overflow = false;
        d.dma_avail = 96;
        d.arrive_after_ack = 32;
    });
    assert_eq!(drain_snapshots(&mut out), (0, 3, 0));
    assert_eq!(out.map(|s| s.time), [100_000, 200_000, 300_000, 0]);
    assert_dma_cursor(size + 96, 0);
    DRIVER.with_borrow(|d| assert_eq!(d.cursor_reads, 4 + 4));
    assert_eq!(drain_snapshots(&mut out), (0, 0, 0));
    DRIVER.with_borrow(|d| assert_eq!(d.cursor_reads, 4 + 5));
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
    assert_eq!(counters::rupti_pm_auto_close(0), 0);
}

#[test]
fn stopped_terminal_discard_retries_whole_packet_and_requires_clean_restart() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    stopped_channel(Driver {
        dma_avail: 67,
        dma_overflow: true,
        ..Default::default()
    });
    let mut out = [counters::FullSnapshot::default(); 2];
    assert_eq!(drain_snapshots(&mut out), (0, 0, 1));
    assert_dma_cursor(64, 3);
    DRIVER.with_borrow_mut(|d| {
        d.dma_avail += 29;
        d.ack_error = -5;
        d.writes.clear();
    });
    assert_eq!(drain_snapshots(&mut out), (-5, 0, 0));
    assert_dma_cursor(64, 32);
    let pending = counters::stream_acc();
    assert!(pending.overflow_pending && pending.overflow_seen && pending.tail_pending);
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -16);
    DRIVER.with_borrow_mut(|d| d.dma_overflow = false);
    assert_eq!(drain_snapshots(&mut out), (0, 0, 1));
    assert_dma_cursor(96, 0);
    let terminal = counters::stream_acc();
    assert!(!terminal.overflow_pending && !terminal.overflow_seen && !terminal.tail_pending);
    assert!(terminal.backlog_dirty);

    DRIVER.with_borrow_mut(|d| d.dma_overflow = true);
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -11);
    assert_dma_cursor(96, 0);
    DRIVER.with_borrow_mut(|d| {
        d.dma_overflow = false;
        d.skew_query = d.cursor_reads + 2;
    });
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -11);
    assert_dma_cursor(96, 0);
    DRIVER.with_borrow(|d| {
        assert_eq!(d.cursor_reads, d.skew_query);
        assert!(d.writes.is_empty());
    });
    assert!(counters::stream_acc().backlog_dirty);
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
    assert_dma_cursor(96, 0);
    assert!(!counters::stream_acc().backlog_dirty);
    assert_eq!(counters::rupti_pm_auto_close(0), 0);
}

#[test]
fn stopped_tail_requires_empty_read_or_repeated_overflow() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for (gap, persistent) in [(false, false), (true, true), (true, false)] {
        DRIVER.replace(Driver {
            card_info: true,
            extra_pools: true,
            lts_count: 188,
            dma_packets: vec![
                [0, 0x0e00_ff00, 0, 0, 1, 0, 1_000_000, 0],
                [0, 0x0e00_ff00, 0, 0, 2, 0, 1_100_000, 0],
                [191_700, 0x0a01_5100, 100, 0, 0, 0, 2, 0],
                [0; 8],
                [0; 8],
                [0; 8],
                [0, 0x0e00_ff00, 0, 0, 3, 0, 2_000_000, 0],
                [0, 0x0e00_ff00, 0, 0, 4, 0, 2_100_000, 0],
            ],
            ..Default::default()
        });
        assert_eq!(counters::rupti_pm_auto_open(0), 0);
        assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
        DRIVER.with_borrow_mut(|d| d.dma_avail = 96);
        let drain = |limit| {
            let mut out = [counters::FullSnapshot::default(); 2];
            drain_snapshots(&mut out[..limit])
        };
        assert_eq!(drain(2), (0, 1, 0));
        DRIVER.with_borrow(|d| assert_eq!(d.cursor_reads, 4 + 1));
        assert_dma_cursor(96, 0);
        assert_eq!(counters::rupti_pm_stream_stop(0), 0);
        let before = counters::stream_acc();
        assert!(before.tail_pending && before.has_pending && !before.overflow_seen);
        assert_ne!(before.cur_words, [0; 20]);
        let mut peaks = [0; 3];
        assert_eq!(unsafe { counters::rupti_pm_peaks(0, &mut peaks) }, 0);
        assert_ne!(peaks[1], 0);
        DRIVER.with_borrow_mut(|d| d.writes.clear());
        let busy = || {
            assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -16);
            assert_eq!(
                counters::rupti_pm_stream_start_gen(0, 100_000, peaks[2], 1),
                -16
            );
            DRIVER.with_borrow(|d| assert!(d.writes.is_empty()));
            let mut current = [0; 3];
            assert_eq!(unsafe { counters::rupti_pm_peaks(0, &mut current) }, 0);
            assert_eq!(current, peaks);
        };
        busy();
        assert_eq!(counters::stream_acc().cur_words, before.cur_words);
        if gap {
            DRIVER.with_borrow_mut(|d| {
                d.dma_avail = 67;
                d.dma_overflow = true;
                d.ack_error = -16;
            });
            assert_eq!(drain(2), (-16, 0, 0));
            assert_dma_cursor(96, 67);
            let retry = counters::stream_acc();
            assert_eq!(
                (retry.get, retry.cur_words, retry.prev_ts),
                (before.get, before.cur_words, before.prev_ts)
            );
            assert!(retry.has_pending && retry.tail_pending && !retry.overflow_seen);
            assert_eq!(drain(2), (0, 0, 1));
            assert_dma_cursor(160, 3);
            let first = counters::stream_acc();
            assert_eq!(
                (first.get, first.cur_words, first.prev_ts),
                (160, [0; 20], 0)
            );
            assert!(first.overflow_seen && first.tail_pending && !first.has_pending);
            busy();
            DRIVER.with_borrow_mut(|d| d.dma_overflow = persistent);
            assert_eq!(drain(2), (0, 0, 1));
            assert_dma_cursor(160, 3);
            let terminal = counters::stream_acc();
            assert!(!terminal.overflow_seen && !terminal.tail_pending && terminal.backlog_dirty);
            assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -11);
            assert_dma_cursor(160, 3);
            DRIVER.with_borrow_mut(|d| {
                assert!(d.writes.is_empty());
                d.dma_avail += 29;
                d.dma_overflow = false;
            });
        } else {
            assert_eq!(drain(1), (0, 1, 0));
            assert!(counters::stream_acc().tail_pending);
            busy();
            assert_eq!(counters::stream_acc().cur_words, before.cur_words);
            let mut packet = counters::FullSnapshot::default();
            let (mut count, mut overflow, mut lts) = (1, 1, 0);
            assert_eq!(
                unsafe {
                    counters::rupti_pm_stream_drain_gen(
                        0,
                        peaks[2],
                        &mut packet,
                        1,
                        &mut count,
                        &mut overflow,
                        &mut lts,
                    )
                },
                0
            );
            assert_eq!((count, overflow, lts), (0, 0, peaks[1]));
        }
        let done = counters::stream_acc();
        assert!(!done.tail_pending && !done.overflow_seen);
        assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
        let mut restarted = [0; 3];
        assert_eq!(unsafe { counters::rupti_pm_peaks(0, &mut restarted) }, 0);
        assert_eq!(restarted, [peaks[0], 0, peaks[2]]);
        assert_dma_cursor(if gap { 192 } else { 96 }, 0);
        assert!(!counters::stream_acc().backlog_dirty);
        if gap {
            DRIVER.with_borrow_mut(|d| d.dma_avail = 64);
            let mut out = [counters::FullSnapshot::default(); 2];
            assert_eq!(drain_snapshots(&mut out), (0, 1, 0));
            assert_eq!(out[0].time, 2_000_000);
            assert_dma_cursor(256, 0);
            assert_eq!(counters::stream_acc().cur_ts, 2_100_000);
            assert_eq!(counters::rupti_pm_stream_stop(0), 0);
            assert_eq!(drain_snapshots(&mut out), (0, 1, 0));
            assert_eq!(out[0].time, 2_100_000);
            assert_dma_cursor(256, 0);
            assert_eq!(drain(2), (0, 0, 0));
            assert!(!counters::stream_acc().tail_pending);
            assert_dma_cursor(256, 0);
        }
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
    }
}

#[test]
fn required_units_roll_back_before_trigger_and_allow_available_subset() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for (base, required, available) in [
        (
            0x20_0800,
            (1 << 3) | (1 << 9) | (1 << 10),
            (1 << 0) | (1 << 4) | (1 << 6),
        ),
        (0x18_1c00, 1 << 5, 1 << 2),
    ] {
        DRIVER.replace(Driver {
            card_info: true,
            arch: 0x180,
            extra_pools: true,
            ..Default::default()
        });
        let mut peaks = [0; 3];
        assert_eq!(
            unsafe { counters::rupti_pm_auto_open_peaks(0, &mut peaks) },
            0
        );
        let start = |mask| counters::rupti_pm_stream_start_gen(0, 100_000, peaks[2], mask);
        DRIVER.with_borrow_mut(|d| {
            d.reject_write = Some(base + 0x108);
            d.writes.clear();
        });
        assert_eq!(start(required | available), -95);
        assert_eq!(counters::stream_state(), (false, 0));
        let rollback = DRIVER.with_borrow_mut(|d| {
            assert_eq!(d.rejected_batches, 1);
            assert!(!d.writes.contains(&(0x24aafc, 1)));
            std::mem::take(&mut d.writes)
        });
        assert_eq!(start(available), 0);
        let armed = counters::armed_bases();
        assert!(!armed.contains(&base));
        assert!(!armed.contains(&0x26_0000));
        assert_eq!(armed.contains(&0x20_0c00), available == 4);
        assert_eq!(counters::stream_state(), (true, armed.len()));
        let disarms: Vec<_> = armed[..1]
            .iter()
            .flat_map(|b| [(b + 0x9c, 0), (b + 0x108, 0)])
            .collect();
        assert!(rollback.windows(disarms.len()).any(|w| w == disarms));
        DRIVER.with_borrow(|d| assert!(d.writes.contains(&(0x24aafc, 1))));
        assert_eq!(counters::rupti_pm_stream_stop_gen(0, peaks[2]), 0);
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
    }
}

#[test]
fn rejected_muxes_exclude_only_dependent_units() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for (arch, imp, v, mux_count) in [
        (0x1b0, 2, Variant::Gb202, 6),
        (0x1a0, 0, Variant::Gb100, 6),
        (0x180, 0, Variant::Hopper, 6),
        (0x1b0, 11, Variant::Gb20b, 4),
    ] {
        let muxes = (0..mux_count).filter(|&i| i != 1).map(|i| {
            let (off, _, mask) = pmm_unit_mux_write(v, i).unwrap();
            let (excluded, required) = match i {
                0 => (4, 7),
                2 | 4 => (0x400, 2),
                3 if matches!(v, Variant::Gb20b) => (0x400, 2),
                3 => (0x200, 3),
                5 => (0x1000, 13),
                _ => (0x800, 11),
            };
            assert_eq!(mux_slots_for(v, i), excluded);
            (off, mask, excluded, required)
        });
        let tpcs = [(3, 5), (12, 1)]
            .into_iter()
            .enumerate()
            .map(|(i, (excluded, required))| {
                let (off, _, mask) = pmm_tpc_mux_write(v, 0, i as u32, i as u32).unwrap();
                (off, mask, excluded, required)
            });
        for (offset, mask, excluded, required) in muxes.chain(tpcs) {
            DRIVER.replace(Driver {
                card_info: true,
                arch,
                impl_id: imp,
                mode: 1,
                tpc_mask: 63,
                max_tpc_val: 6,
                ..Default::default()
            });
            let mut peaks = [0; 3];
            assert_eq!(
                unsafe { counters::rupti_pm_auto_open_peaks(0, &mut peaks) },
                0
            );
            let start =
                |bit| counters::rupti_pm_stream_start_gen(0, 100_000, peaks[2], 1u32 << bit);
            DRIVER.with_borrow_mut(|d| {
                d.reject_mux = Some((offset, mask));
                d.writes.clear();
            });
            assert_eq!(start(required), -5, "mux {offset:#x}");
            assert_eq!(counters::stream_state(), (false, 0));
            let rollback = DRIVER.with_borrow_mut(|d| {
                assert_eq!(d.rejected_batches, 1);
                assert!(!d.writes.contains(&(0x2b111c, 1)) && !d.writes.contains(&(0x24aafc, 1)));
                std::mem::take(&mut d.writes)
            });
            assert_eq!(
                counters::rupti_pm_stream_start_gen(0, 100_000, peaks[2], 0),
                0
            );
            let armed = counters::armed_bases();
            let mut disarms = Vec::new();
            for slot in 0..13 {
                if stream_routes(v, u32::MAX) & (1 << slot) == 0 {
                    continue;
                }
                let tpc = pmm_stream_slot_tpc(slot).unwrap_or(0);
                let base = pmm_stream_unit(v, 0, tpc, slot).unwrap().0;
                if excluded & (1 << slot) == 0 {
                    disarms.extend([(base + 0x9c, 0), (base + 0x108, 0)]);
                    assert!(armed.contains(&base));
                } else {
                    assert!(!armed.contains(&base));
                    DRIVER.with_borrow(|d| {
                        assert!(!rollback
                            .iter()
                            .chain(&d.writes)
                            .any(|&(off, _)| off == base + 0x108))
                    });
                }
            }
            assert!(!rollback.windows(disarms.len()).any(|w| w == disarms));
            assert_eq!(counters::rupti_pm_stream_stop_gen(0, peaks[2]), 0);
            DRIVER.with_borrow(|d| assert!(d.writes.windows(disarms.len()).any(|w| w == disarms)));
            assert_eq!(counters::rupti_pm_auto_close(0), 0);
        }
    }
}

#[test]
fn failed_rollback_preserves_units_until_disarm_succeeds() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for retry in 0..3 {
        DRIVER.replace(Driver {
            card_info: true,
            arch: 0x180,
            extra_pools: true,
            ..Default::default()
        });
        let mut peaks = [0; 3];
        assert_eq!(
            unsafe { counters::rupti_pm_auto_open_peaks(0, &mut peaks) },
            0
        );
        let generation = peaks[2];
        DRIVER.with_borrow_mut(|d| {
            d.reject_write = Some(0x9a01e0);
            d.reject_disarm = true;
            d.writes.clear();
        });
        assert_eq!(
            counters::rupti_pm_stream_start_gen(0, 100_000, generation, 9),
            -95
        );
        let armed = counters::armed_bases();
        assert_eq!(armed.len(), 72);
        DRIVER.with_borrow_mut(|d| {
            assert!(!d.writes.contains(&(0x24aafc, 1)));
            d.writes.clear();
            d.reject_write = None;
        });
        for rc in [
            counters::rupti_pm_stream_stop(0),
            counters::rupti_pm_stream_stop_gen(0, generation),
            counters::rupti_pm_auto_close(0),
            counters::rupti_pm_auto_close_gen(0, generation),
        ] {
            assert_eq!(rc, -5);
        }
        assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -16);
        assert_eq!(counters::stream_state(), (false, armed.len()));
        assert_eq!(counters::armed_bases(), armed);
        DRIVER.with_borrow_mut(|d| {
            let chunk: Vec<_> = armed[armed.len() - 61..]
                .iter()
                .flat_map(|b| [(b + 0x9c, 0), (b + 0x108, 0)])
                .collect();
            assert!(!d.writes.is_empty());
            assert!(d.writes.chunks(chunk.len()).all(|writes| writes == chunk));
            d.writes.clear();
            d.reject_disarm = false;
        });
        match retry {
            0 => {
                assert_eq!(counters::rupti_pm_stream_stop(0), 0);
                assert_eq!(counters::stream_state(), (false, 0));
            }
            1 => assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -16),
            _ => (),
        }
        assert_eq!(counters::rupti_pm_auto_close_gen(0, generation), 0);
        let disarms: Vec<_> = armed
            .rchunks(61)
            .flatten()
            .flat_map(|b| [(b + 0x9c, 0), (b + 0x108, 0)])
            .collect();
        DRIVER.with_borrow(|d| assert!(d.writes.starts_with(&disarms)));
    }
}

#[test]
fn active_restart_preserves_buffer_and_registers() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    DRIVER.replace(Driver {
        card_info: true,
        arch: 0x180,
        extra_pools: true,
        dma_packets: vec![
            [0, 0x0e00_ff00, 0, 0, 1, 0, 2_000_000, 0],
            [18_000, 0x0601_f500, 400, 0, 0, 0, 1, 0],
        ],
        ..Default::default()
    });
    let mut peaks = [0; 3];
    assert_eq!(
        unsafe { counters::rupti_pm_auto_open_peaks(0, &mut peaks) },
        0
    );
    DRIVER.with_borrow_mut(|d| {
        d.writes.clear();
        d.reject_muxes = true;
    });
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -5);
    assert_eq!(counters::stream_state(), (false, 0));
    DRIVER.with_borrow_mut(|d| {
        assert_eq!(d.rejected_batches, 6);
        assert!(!d.writes.contains(&(0x24aafc, 1)));
        d.reject_muxes = false;
    });
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
    DRIVER.with_borrow_mut(|d| d.dma_avail = 64);
    let armed = counters::armed_bases();
    let mut out = counters::FullSnapshot::default();
    let (mut count, mut overflow) = (0, 0);
    assert_eq!(
        unsafe { counters::rupti_pm_stream_drain(0, &mut out, 1, &mut count, &mut overflow) },
        0
    );
    let before = counters::stream_acc();
    assert!(before.has_pending && before.get > 0);
    DRIVER.with_borrow_mut(|d| d.writes.clear());
    assert_eq!(counters::rupti_pm_stream_start(0, 200_000), -16);
    assert_eq!(
        counters::rupti_pm_stream_start_gen(0, 200_000, peaks[2], 1),
        -16
    );
    let after = counters::stream_acc();
    assert_eq!(counters::stream_state(), (true, armed.len()));
    assert_eq!(counters::armed_bases(), armed);
    assert_eq!(
        (
            after.get,
            after.has_pending,
            after.cur_ts,
            after.prev_ts,
            after.lts_clk_khz,
            after.cur_words,
            after.cur_sm0_parts
        ),
        (
            before.get,
            before.has_pending,
            before.cur_ts,
            before.prev_ts,
            before.lts_clk_khz,
            before.cur_words,
            before.cur_sm0_parts
        )
    );
    DRIVER.with_borrow(|d| assert!(d.writes.is_empty()));
    assert_eq!(counters::rupti_pm_auto_close(0), 0);
}

#[test]
fn unknown_counter_slot_never_writes_registers() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    DRIVER.replace(Driver {
        card_info: true,
        arch: 0x180,
        extra_pools: true,
        ..Default::default()
    });
    let mut peaks = [0; 3];
    assert_eq!(
        unsafe { counters::rupti_pm_auto_open_peaks(0, &mut peaks) },
        0
    );
    DRIVER.with_borrow_mut(|d| d.writes.clear());
    assert_eq!(
        counters::rupti_pm_stream_start_gen(0, 100_000, peaks[2], 1 << 20),
        -95
    );
    DRIVER.with_borrow(|d| assert!(d.writes.is_empty()));
    assert_eq!(counters::stream_state(), (false, 0));
    assert_eq!(counters::rupti_pm_auto_close(0), 0);
}

#[test]
fn optional_unit_rejection_leaves_no_disarm_obligation() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    let base = 0x20_0c00; // Hopper LTS.
    for offset in [base + 0x9c, base + 0x108] {
        DRIVER.replace(Driver {
            card_info: true,
            arch: 0x180,
            extra_pools: true,
            ..Default::default()
        });
        assert_eq!(counters::rupti_pm_auto_open(0), 0);
        DRIVER.with_borrow_mut(|d| {
            d.reject_write = Some(offset);
            d.writes.clear();
        });
        assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
        let armed = counters::armed_bases();
        assert!(!armed.contains(&base));
        assert!(armed.contains(&(base - 0x400)) && armed.contains(&0x26_0000));
        // Keep rejecting the register throughout shutdown.
        assert_eq!(counters::rupti_pm_stream_stop(0), 0);
        DRIVER.with_borrow(|d| {
            assert_eq!(d.rejected_batches, 1);
            assert!(!d
                .writes
                .iter()
                .any(|(reg, _)| (base..base + 0x200).contains(reg)));
        });
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
    }
}

#[test]
fn r535_default_pages_and_failed_prefix_preserve_status() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for driver_prefix in [*b"545.", *b"610.", *b"535x", *b"5x5.", [0; 4]] {
        for pre_545_status in [0x40, 0x3a] {
            DRIVER.replace(Driver {
                card_info: true,
                arch: 0x180,
                mode: 1,
                driver_prefix,
                pre_545_status,
                ..Default::default()
            });
            assert_eq!(counters::rupti_pm_auto_open(0), pre_545_status as i32);
            assert_eq!(DRIVER.take().mem_attrs, [(128, 0x2a00_0000)]);
        }
    }
    for first in [0, 0x40, 0x3a, 0x51] {
        DRIVER.replace(Driver {
            card_info: true,
            arch: 0x180,
            mode: 1,
            pre_545_status: first,
            legacy_status: 0x22,
            ..Default::default()
        });
        assert_eq!(counters::rupti_pm_auto_open(0), first as i32);
        if first == 0 {
            assert_eq!(counters::rupti_pm_auto_close(0), 0);
        }
        let d = DRIVER.take();
        let expected = match first {
            0 => vec![128, 128],
            0x40 | 0x3a => vec![128, 120],
            _ => vec![128],
        };
        assert_eq!(
            d.mem_attrs,
            expected
                .into_iter()
                .map(|n| (n, 0x2a00_0000))
                .collect::<Vec<_>>()
        );
    }
}

#[test]
fn shared_credit_failures_never_replace_allocations_with_gpc_only() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for (pool_status, total_status, set_status, set_reply, expected) in [
        (0x51, 0, 0, 0, 0x51),
        (0x56, 0x51, 0, 0, 0x51),
        (0x56, 0, 0x51, 0, 0x51),
        (0x56, 0, 0, 1, -5),
        (0, 0, 0x51, 0, 0x51),
    ] {
        DRIVER.replace(Driver {
            card_info: true,
            arch: 0x180,
            pool_status,
            total_status,
            set_status,
            set_reply,
            extra_pools: true,
            ..Default::default()
        });
        assert_eq!(counters::rupti_pm_auto_open(0), expected);
        let d = DRIVER.take();
        assert_eq!(
            d.credit_requests.len(),
            usize::from(set_status != 0 || set_reply != 0)
        );
        for request in d.credit_requests {
            assert_eq!(request.len(), 10);
            for (i, entry) in request[..8].iter().enumerate() {
                assert_eq!(entry[0], 2 | (i as u16) << 8);
            }
            assert_eq!(&request[8..], &[[1, 16], [3, 16]]);
        }
    }
}

#[test]
fn r535_legacy_mem_params_fallback() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for pre_545_status in [0x40, 0x3a] {
        DRIVER.replace(Driver {
            card_info: true,
            arch: 0x180,
            impl_id: 0,
            mode: 1,
            pre_545_status,
            ..Default::default()
        });
        assert_eq!(counters::rupti_pm_auto_open(0), 0);
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
        let d = DRIVER.take();
        assert_eq!(
            d.mem_attrs,
            [
                (128, 0x2a00_0000),
                (120, 0x2a00_0000),
                (128, 0x2a00_0000),
                (120, 0x2a00_0000),
            ]
        );
        assert_eq!(d.credits, vec![16; 10]);
    }
}

#[test]
fn ada_periodic_muxes_and_release_retry() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for impl_id in [2, 3] {
        DRIVER.replace(Driver {
            card_info: true,
            mode: 1,
            arch: 0x190,
            impl_id,
            extra_pools: true,
            ..Default::default()
        });
        let mut peaks = [0; 3];
        assert_eq!(
            unsafe { counters::rupti_pm_auto_open_peaks(0, &mut peaks) },
            0
        );
        assert_eq!(counters::rupti_pm_supported_counters(0, peaks[2]), 0x66ff);
        assert_eq!(
            counters::rupti_pm_stream_start_gen(0, 100_000, peaks[2], 0x66ff),
            -95
        );
        assert_eq!(
            counters::rupti_pm_stream_start_gen(0, 100_000, peaks[2], 0),
            0
        );
        DRIVER.with_borrow_mut(|d| {
            for write in [
                (0x504304, 0x808281),
                (0x504b04, 0xb1ff80),
                (0x180440, 0x171d1c),
                (0x181050, 0x72625242),
                (0x180650, 0x79787776),
                (0x181250, 0x6f5f4f3f),
                (0x17e350, 1),
                (0x9a01e0, 0xe1),
                (0x884f4, 0x800001cb),
                (0x200250, 0x1716),
                (0x200650, 0x59585756),
                (0x240050, 0x1a34),
            ] {
                assert!(d.writes.contains(&write), "missing Ada write {write:x?}");
            }
            assert!(!d.writes.iter().any(|&(off, _)| off == 0x419b04));
            d.release_enodev = true;
        });
        assert_eq!(counters::rupti_pm_auto_close_gen(0, peaks[2]), -19);
        let mut out = [u64::MAX; 3];
        assert_eq!(unsafe { counters::rupti_pm_peaks(0, &mut out) }, -16);
        assert_eq!(out, [u64::MAX; 3]);
        assert_eq!(counters::rupti_pm_auto_close_gen(0, peaks[2]), 0);
        assert_eq!(unsafe { counters::rupti_pm_peaks(0, &mut out) }, -19);
        let d = DRIVER.take();
        assert_eq!(d.opened.len(), d.closed.len());
        assert_eq!(d.freed, 1);
    }
}

#[test]
fn hopper_gh100_periodic_pma_dma_stream() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    let packets = vec![
        [0, 0x0e00_ff00, 0, 0, 1, 0, 2_000_000, 0],
        [18_000, 0x0601_f500, 400, 123, 0, 0, 1, 0],
        [0, 0x0601_f300, 11, 12, 13, 14, 1, 0],
        [0, 0x0a01_4f00, 100, 200, 0, 0, 1, 0],
        [0, 0x0e00_ff00, 0, 0, 2, 0, 2_100_000, 0],
        [36_000, 0x0601_f500, 120, 0, 0, 0, 2, 0],
    ];
    let avail = (packets.len() * 32) as u64;
    DRIVER.replace(Driver {
        card_info: true,
        mode: 1,
        tpc_mask: 0x137,
        max_tpc_val: 9,
        arch: 0x180, // Variant::Hopper (GH100)
        impl_id: 0,
        extra_pools: true,
        dma_packets: packets,
        ..Default::default()
    });
    assert_eq!(counters::rupti_pm_auto_open(0), 0);
    counters::check_busy_peaks(0, [0, 0]);
    // Hopper must start hardware periodic PMA DMA directly (0, not -95)!
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
    DRIVER.with_borrow_mut(|d| d.dma_avail = avail);
    let mut out = [
        counters::FullSnapshot::default(),
        counters::FullSnapshot::default(),
    ];
    let mut count = 0usize;
    let mut overflow = 0i32;
    assert_eq!(
        unsafe {
            counters::rupti_pm_stream_drain(
                0,
                out.as_mut_ptr(),
                out.len(),
                &mut count,
                &mut overflow,
            )
        },
        0
    );
    assert_eq!(overflow, 0);
    assert_eq!(count, 1);
    assert_eq!(out[0].time, 2_000_000);
    assert_eq!(out[0].words[4], 18_000);
    assert_eq!(out[0].words[6], 400);
    assert_eq!(out[0].words[0], 123);
    assert_eq!(&out[0].words[11..15], &[0, 0, 11, 12]);
    assert_eq!(out[0].words[3], 300);
    assert_eq!(out[0].words[9], 100);
    assert_eq!(out[0].words[10], 200);
    assert_eq!(counters::rupti_pm_stream_stop(0), 0);
    assert_eq!(counters::rupti_pm_auto_close(0), 0);
    let d = DRIVER.take();
    assert_eq!(d.credits, vec![16; 10]);
    for write in [
        (0x24ab00, 10_800),
        (0x24ab04, 0),
        (0x24aafc, 0x0010_0106),
        (0x24aa20, 0x8000_0002),
        (0x24aa44, 0x0400_0000),
        (0x24ab5c, 0),
        (0x42440c, 0x3000_6f6f),
        (0x506304, 0x80b1_ff80),
        (0x180a40, 0x0017_1d1c),
        (0x181c50, 0x7464_5444),
        (0x181e50, 0x6f5f_4f3f),
        (0x17e350, 1),
        (0x17e378, 0),
        (0x9a01e0, 0x5a1),
        (0x879e0, 0x8000_0000),
        (0x260050, 0x3938),
    ] {
        assert!(d.writes.contains(&write), "missing GH100 write {write:x?}");
    }
    assert!(!d
        .writes
        .iter()
        .any(|(off, _)| (0xa0e500..=0xa8ed04).contains(off)));
    assert!(d
        .writes
        .windows(2)
        .any(|w| w == [(0x24aa44, 1), (0x24aafc, 1)]));
    assert!(d
        .writes
        .windows(2)
        .any(|w| w == [(0x24aafc, 0), (0x24aa44, 0)]));
    assert!(!d.writes.iter().any(|&(off, _)| matches!(off,
        0x419800..=0x419fff | 0x244000..=0x2441ff | 0x24a600..=0x24a72c | 0x181000..=0x1811ff)));
}

#[test]
fn gb202_no_sys_collision_and_gpc1_spill() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    // One active TPC per GPC forces L1TEX and tensor onto GPC 1.
    DRIVER.replace(Driver {
        card_info: true,
        mode: 1,
        arch: 0x1b0,
        impl_id: 2,
        gpc_mask: 0x3,
        tpc_mask: 1,
        max_tpc_val: 4,
        ..Default::default()
    });
    assert_eq!(counters::rupti_pm_auto_open(0), 0);
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
    assert_eq!(counters::rupti_pm_stream_stop(0), 0);
    assert_eq!(counters::rupti_pm_auto_close(0), 0);
    let d = DRIVER.take();
    // Zero legacy 0x20_0000 (PMA_TAG_SYS) or 0x20_0a00 (PMA_TAG_SM1) collision!
    assert!(!d.writes.contains(&(0x20_0128, 0x3f4)));
    assert!(!d.writes.contains(&(0x20_0108, 0x0400_0000)));
    assert!(!d.writes.contains(&(0x20_0b28, 0x3f6)));
    assert_eq!(
        d.writes
            .iter()
            .filter(|&&w| w.1 == 0x3f3 && (w.0 & 0x1ff) == 0x128)
            .count(),
        1
    );
    assert!(d.writes.contains(&(0x26_3128, 0x3f3)));
    assert!(d.writes.contains(&(0x20_1928, 0x3f6)));
    // Co-located SM0 active cycles programmed on 0x20_0800!
    assert!(d.writes.contains(&(0x20_0824, 0x0208_0001)));
    assert!(d.writes.contains(&(0x20_0840, 0x0017_1d1c)));
    // Never touch GPC TPC broadcast (0x504304 / 0x514304); unicast logical TPCs start at 0x505304.
    assert!(!d
        .writes
        .iter()
        .any(|&(off, _)| off == 0x0050_4304 || off == 0x0051_4304));
    assert!(d.writes.contains(&(0x0050_5304, 0x0080_8281)));
    assert!(d.writes.contains(&(0x0051_5304, 0x00b1_fe80)));
    assert!(d.writes.contains(&(0x20_4928, 0x3f7)));
    assert!(d.writes.contains(&(0x20_5928, 0x3f8)));
    assert!(d.writes.contains(&(0x20_489c, 0)));
    assert!(d.writes.contains(&(0x20_589c, 0)));
}

#[test]
fn memory_width_fallback() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    let mut previous = 0;
    for (arch, width, error, rc, expected) in [
        (0x1a0, 0, false, 0, 8_183_808_000_000),
        (0x1a0, 7936, true, 0, 8_183_808_000_000),
        (0x1a0, 7936, false, 1, 0),
        (0x1a0, 7936, true, 1, 0),
        (0x170, 0, false, 0, 0),
        (0x1b0, 0, false, 0, 0),
        (0x170, 256, false, 0, 0),
        (0x1b0, 256, false, 0, 0),
    ] {
        DRIVER.replace(Driver {
            card_info: true,
            mode: 1,
            arch,
            impl_id: 0xb,
            gpc_mask: 0xf,
            tpc_mask: 0x3f,
            max_tpc_val: 6,
            fb_error: error,
            fb_width: Some(width),
            memory_width: 8192,
            cuda_reply: Some((36, rc, if arch == 0x1a0 { 3_996_000 } else { 8_533_000 })),
            ..Default::default()
        });
        assert_eq!(counters::rupti_pm_auto_open(0), 0);
        let mut peaks = [u64::MAX; 3];
        assert_eq!(unsafe { counters::rupti_pm_peaks(0, &mut peaks) }, 0);
        assert_eq!(peaks[..2], [expected, 0]);
        assert!(peaks[2] > previous);
        previous = peaks[2];
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
        let d = DRIVER.take();
        assert_eq!(d.attributes.contains(&36), arch == 0x1a0);
        assert_eq!(
            d.attributes.contains(&37),
            arch == 0x1a0 && (width == 0 || error)
        );
        assert_eq!((d.lib_opens, d.lib_closes), (1, 1));
    }
}

#[test]
fn sparse_initial_banks_and_trigger_lifetime() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for map_status in [0, 0x51] {
        DRIVER.replace(Driver {
            card_info: true,
            mode: 1,
            arch: 0x180,
            gpc_mask: 2,
            tpc_mask: 0x2a,
            max_tpc_val: 9,
            disabled_banks: vec![0x180a00, 0x181c00, 0x188a00, 0x189c00],
            map_status,
            ..Default::default()
        });
        assert_eq!(counters::rupti_pm_auto_open(0), map_status as i32);
        if map_status == 0 {
            assert_eq!(counters::rupti_pm_auto_close(0), 0);
        }
        let d = DRIVER.take();
        assert!(!d
            .writes
            .iter()
            .any(|&(off, val)| matches!(off, 0x24aa44 | 0x24aafc) && val == 1));
        for base in [0x188c00, 0x189e00] {
            assert!(d
                .writes
                .iter()
                .any(|&(off, _)| (base..base + 0x130).contains(&off)));
        }
    }
    DRIVER.replace(Driver {
        card_info: true,
        mode: 1,
        arch: 0x180,
        max_tpc_val: 10,
        tpc_mask: 0x3ff,
        ..Default::default()
    });
    assert_ne!(counters::rupti_pm_auto_open(0), 0);
    assert!(DRIVER.take().writes.is_empty());
}

#[test]
fn chip_supported_masks_reject_before_register_writes() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for (arch, impl_id, tpc_mask, mask) in [
        (0x180, 0, 63, 0x66ff),
        (0x1a0, 0, 63, 0x66ff),
        (0x1a0, 1, 63, 0x66ff),
        (0x1b0, 2, 63, 0x66ff),
        (0x1b0, 11, 63, 0xf7),
        (0x180, 0, 32, 0x667d),
        (0x1a0, 0, 32, 0x667d),
        (0x1a0, 1, 32, 0x667d),
        (0x1b0, 2, 32, 0x667d),
        (0x1b0, 11, 32, 0x75),
    ] {
        DRIVER.replace(Driver {
            card_info: true,
            mode: 1,
            arch,
            impl_id,
            max_tpc_val: 6,
            gpc_mask: 1,
            tpc_mask,
            ..Default::default()
        });
        let mut peaks = [0; 3];
        assert_eq!(
            unsafe { counters::rupti_pm_auto_open_peaks(0, &mut peaks) },
            0
        );
        assert_eq!(counters::rupti_pm_supported_counters(0, peaks[2]), mask);
        DRIVER.with_borrow_mut(|d| d.writes.clear());
        for bit in 0..32 {
            if (mask as u32) & (1 << bit) == 0 {
                assert_eq!(
                    counters::rupti_pm_stream_start_gen(0, 100_000, peaks[2], 1 << bit),
                    -95
                );
            }
        }
        DRIVER.with_borrow(|d| assert!(d.writes.is_empty()));
        assert_eq!(counters::rupti_pm_auto_close_gen(0, peaks[2]), 0);
    }
}

#[test]
fn indeterminate_mux_and_partial_trigger_are_cleared() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for reply in [Ok(0), Err(-16)] {
        DRIVER.replace(Driver {
            card_info: true,
            mode: 1,
            arch: 0x1a0,
            committed_program_reply: Some((0xe6e0b4, reply)),
            ..Default::default()
        });
        let mut peaks = [0; 3];
        assert_eq!(
            unsafe { counters::rupti_pm_auto_open_peaks(0, &mut peaks) },
            0
        );
        DRIVER.with_borrow_mut(|d| {
            d.registers.insert(0xe6e0b4, 0xa55a);
        });
        let rc = counters::rupti_pm_stream_start_gen(0, 100_000, peaks[2], 0x6000);
        assert_eq!(rc, if reply.is_err() { -16 } else { -5 });
        DRIVER.with_borrow(|d| {
            assert!(d.writes.contains(&(0xe6e0b4, 0x108)));
            assert_eq!(d.registers[&0xe6e0b4], 0xa55a);
        });
        assert_eq!(counters::rupti_pm_auto_close_gen(0, peaks[2]), 0);
    }
    DRIVER.replace(Driver {
        card_info: true,
        mode: 1,
        arch: 0x180,
        partial_activation: true,
        ..Default::default()
    });
    assert_eq!(counters::rupti_pm_auto_open(0), 0);
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -5);
    DRIVER.with_borrow(|d| {
        assert!(d.writes.contains(&(0x24aa44, 1)));
        assert!(!d.writes.contains(&(0x24aafc, 1)));
        assert!(d
            .writes
            .windows(2)
            .any(|w| w == [(0x24aafc, 0), (0x24aa44, 0)]));
        assert_eq!((d.registers[&0x24aa44] | d.registers[&0x24aafc]) & 1, 0);
    });
    assert_eq!(counters::rupti_pm_auto_close(0), 0);
}

#[test]
fn mux_preimages_survive_rollback_stop_close_and_retry() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    let initial = [
        (0x17e378, 0xa5a5),
        (0x17e350, 0x5a),
        (0x505304, 0x81),
        (0x506304, 0x85),
        (0x507304, 0x91),
    ];
    for action in ["rollback", "stop", "close", "retry", "read"] {
        DRIVER.replace(Driver {
            card_info: true,
            mode: 1,
            arch: 0x180,
            registers: initial.into_iter().collect(),
            ..Default::default()
        });
        let mut peaks = [0; 3];
        assert_eq!(
            unsafe { counters::rupti_pm_auto_open_peaks(0, &mut peaks) },
            0
        );
        DRIVER.with_borrow_mut(|d| {
            d.reject_read = (action == "read").then_some(0x17e378);
            d.reject_units = action == "rollback";
            d.writes.clear();
        });
        let rc = counters::rupti_pm_stream_start_gen(0, 100_000, peaks[2], 4);
        match action {
            "read" => {
                assert_eq!(rc, -5);
                DRIVER.with_borrow(|d| assert!(!d.writes.iter().any(|&(off, _)| off == 0x17e378)));
            }
            "rollback" => assert_eq!(rc, -5),
            _ => {
                assert_eq!(rc, 0);
                DRIVER.with_borrow(|d| assert_ne!(d.registers[&0x17e378], 0xa5a5));
                if action == "retry" {
                    DRIVER.with_borrow_mut(|d| d.reject_write = Some(0x17e378));
                    assert_ne!(counters::rupti_pm_stream_stop_gen(0, peaks[2]), 0);
                    assert_ne!(counters::rupti_pm_auto_close_gen(0, peaks[2]), 0);
                    DRIVER.with_borrow_mut(|d| d.reject_write = None);
                } else if action == "stop" {
                    assert_eq!(counters::rupti_pm_stream_stop_gen(0, peaks[2]), 0);
                }
            }
        }
        let restored = |d: &Driver| {
            assert!(!d.writes.iter().any(|&(off, _)| off == 0x424304));
            for (off, value) in initial {
                assert_eq!(d.registers[&off], value, "{action} {off:x}");
            }
        };
        if !matches!(action, "close" | "retry") {
            DRIVER.with_borrow(restored);
        }
        assert_eq!(counters::rupti_pm_auto_close_gen(0, peaks[2]), 0);
        restored(&DRIVER.take());
    }
}

#[test]
fn release_failure_keeps_fds_and_generation_until_retry() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for unmap in [true, false] {
        DRIVER.replace(Driver {
            card_info: true,
            mode: 1,
            arch: 0x180,
            ..Default::default()
        });
        let mut peaks = [0; 3];
        assert_eq!(
            unsafe { counters::rupti_pm_auto_open_peaks(0, &mut peaks) },
            0
        );
        let before = DRIVER.with_borrow_mut(|d| {
            if unmap {
                d.unmap_error = 0x51;
            } else {
                d.reject_write = Some(0x180a9c);
            }
            d.closed.len()
        });
        let rc = counters::rupti_pm_auto_close_gen(0, peaks[2]);
        if unmap {
            assert_eq!(rc, 0x51);
        } else {
            assert_ne!(rc, 0);
        }
        let mut current = peaks;
        let calls = DRIVER.with_borrow(|d| d.calls.len());
        assert_eq!(unsafe { counters::rupti_pm_peaks(0, &mut current) }, -16);
        assert_eq!(
            unsafe { counters::rupti_pm_auto_open_peaks(0, &mut current) },
            -16
        );
        assert_eq!(current, peaks);
        assert_eq!(counters::rupti_pm_auto_open(0), -16);
        assert_eq!(counters::rupti_pm_supported_counters(0, peaks[2]), -19);
        assert_eq!(
            counters::rupti_pm_stream_start_gen(0, 100_000, peaks[2], 0),
            -16
        );
        assert_eq!(counters::rupti_pm_stream_start(0, 100_000), -16);
        let mut out = counters::FullSnapshot::default();
        assert_eq!(
            unsafe { counters::rupti_pm_snapshot_full(0, Some(counters::now), &mut out) },
            -19
        );
        assert_eq!(
            unsafe {
                counters::rupti_pm_stream_drain_gen(
                    0, peaks[2], &mut out, 1, &mut 0, &mut 0, &mut 0,
                )
            },
            -16
        );
        DRIVER.with_borrow_mut(|d| {
            assert_eq!(d.calls.len(), calls);
            assert_eq!((d.closed.len(), d.freed), (before, 0));
            d.reject_write = None;
        });
        assert_eq!(counters::rupti_pm_auto_close_gen(0, peaks[2]), 0);
        let d = DRIVER.take();
        assert_eq!(d.opened.len(), d.closed.len());
        assert_eq!((d.unmapped, d.freed), (if unmap { 2 } else { 1 }, 1));
    }
}

#[test]
fn sparse_gb202_initial_periodic_and_release_agree() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for mask in [0x2a, 2] {
        DRIVER.replace(Driver {
            card_info: true,
            arch: 0x1b0,
            impl_id: 2,
            mode: 1,
            gpc_mask: 2,
            max_tpc_val: 6,
            tpc_mask: mask,
            disabled_banks: vec![0x204800, 0x205800, 0x204c00, 0x205c00],
            ..Default::default()
        });
        let mut peaks = [0; 3];
        assert_eq!(
            unsafe { counters::rupti_pm_auto_open_peaks(0, &mut peaks) },
            0
        );
        let expected = if mask == 2 { 0x667d } else { 0x66ff };
        assert_eq!(counters::rupti_pm_supported_counters(0, peaks[2]), expected);
        if mask == 2 {
            let count = DRIVER.with_borrow(|d| d.writes.len());
            for bit in [1, 7] {
                assert_eq!(
                    counters::rupti_pm_stream_start_gen(0, 100_000, peaks[2], 1 << bit),
                    -95
                );
            }
            DRIVER.with_borrow(|d| assert_eq!(d.writes.len(), count));
        }
        assert_eq!(
            counters::rupti_pm_stream_start_gen(0, 100_000, peaks[2], 0),
            0
        );
        assert_eq!(counters::rupti_pm_auto_close_gen(0, peaks[2]), 0);
        let d = DRIVER.take();
        assert!(!d
            .writes
            .iter()
            .any(|&(off, _)| (0x200000..0x204000).contains(&off)));
        for base in [0x204a00, 0x205a00, 0x180400, 0x263000] {
            assert!(d.writes[..36].contains(&(base + 0x9c, 5)));
            assert!(d.writes[d.writes.len() - 4..].contains(&(base + 0x9c, 0)));
        }
    }
}

#[test]
fn gb100_alias_rejected_before_ioctl() {
    let r = profiler::Rm {
        fd: -1,
        client: 1,
        parent: 2,
        object: 3,
    };
    let mut top = Topology {
        architecture: 0x1a0,
        max_tpc: 10,
        gpcs: 17,
        sms: 2,
        ..Default::default()
    };
    top.counts[16] = 1;
    top.masks[16] = 1 << 7;
    let mut profile = [0; 9];
    unsafe {
        assert_eq!(
            profiler::rupti_pm_program(&r, &counter_ops::BOUNDS, &top, &mut profile),
            -22
        );
        assert_eq!(profiler::rupti_pm_topology_credits(&r, 0, &top), -22);
        assert_eq!(profiler::rupti_pm_stream_credits(&r, 0, &top), -22);
    }
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    DRIVER.replace(Driver {
        card_info: true,
        arch: 0x1a0,
        gpc_mask: 1 << 16,
        tpc_mask: 1 << 7,
        ..Default::default()
    });
    assert_eq!(counters::rupti_pm_auto_open(0), -22);
    assert!(DRIVER.take().writes.is_empty());
}

#[test]
fn extra_credit_pools_and_shared_total_are_bounded() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for (mode, caps) in [
        (0, (3, 7)),
        (3, (20, 20)),
        (3, (2, 5)),
        (0, (0, 7)),
        (0, (7, 0)),
    ] {
        DRIVER.replace(Driver {
            card_info: true,
            mode,
            extra_pools: true,
            pool_caps: caps,
            ..Default::default()
        });
        let rc = counters::rupti_pm_auto_open(0);
        if caps.0 == 0 || caps.1 == 0 {
            assert_eq!(rc, -28);
            assert!(DRIVER.take().credit_requests.is_empty());
            continue;
        }
        assert_eq!(rc, 0);
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
        let d = DRIVER.take();
        assert_eq!(&d.credits[8..], &[caps.0.min(16), caps.1.min(16)]);
        if mode == 3 {
            assert!(d.credits.iter().sum::<u16>() <= 160);
        }
    }
}

#[test]
fn sparse_stream_spills_across_families() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for (arch, imp, stride, sm0, sm1) in [
        (0x180, 0, 0x8000, 0x180a00, 0x181c00),
        (0x190, 2, 0x4000, 0x180400, 0x181000),
        (0x190, 3, 0x4000, 0x180400, 0x181000),
        (0x1a0, 0, 0x8000, 0x180a00, 0x181e00),
        (0x1a0, 1, 0x8000, 0x180a00, 0x181e00),
        (0x1b0, 2, 0x4000, 0x200800, 0x201800),
        (0x1b0, 11, 0x4000, 0x180400, 0x181000),
    ] {
        DRIVER.replace(Driver {
            card_info: true,
            mode: 1,
            arch,
            impl_id: imp,
            gpc_mask: 3,
            tpc_mask: 0b100000,
            max_tpc_val: 6,
            ..Default::default()
        });
        assert_eq!(counters::rupti_pm_auto_open(0), 0);
        assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
        let bases = counters::armed_bases();
        assert_eq!(bases.len(), if imp == 11 { 5 } else { 7 });
        // Ada indexes the periodic PMM by local rank. The other banks use the physical bit.
        let last = if arch == 0x190 { 0 } else { 5 };
        assert!(bases.contains(&(sm0 + stride + last * 0x200)));
        assert!(bases.contains(&(sm1 + stride + last * 0x200)));
        DRIVER.with_borrow(|d| {
            let mux =
                sm_mux(variant(arch, imp).unwrap(), 2) | sm_mux(variant(arch, imp).unwrap(), 3);
            let second_gpc = if arch == 0x190 { 0x50c304 } else { 0x515304 };
            assert!(d.writes.contains(&(second_gpc, mux)));
        });
        assert_eq!(counters::rupti_pm_stream_stop(0), 0);
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
    }
}

#[test]
fn gb20b_lts_and_fbpa_unit_muxes() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    DRIVER.replace(Driver {
        card_info: true,
        mode: 1,
        arch: 0x1b0,
        impl_id: 0xb, // Variant::Gb20b
        gpc_mask: 0xf,
        tpc_mask: 0x3f,
        max_tpc_val: 6,
        fb_width: Some(256),
        lts_count: 16,
        memory_width: 256,
        cuda_reply: Some((36, 0, 8_533_000)),
        dma_packets: vec![
            [0, 0x0e00_ff00, 0, 0, 1, 0, 1_000_000, 0],
            [0, 0x0e00_ff00, 0, 0, 2, 0, 1_100_000, 0],
            [191_700, 0x0a01_5100, 100, 0, 0, 0, 2, 0],
        ],
        ..Default::default()
    });
    assert_eq!(counters::rupti_pm_auto_open(0), 0);
    assert_eq!(counters::rupti_pm_stream_start(0, 100_000), 0);
    DRIVER.with_borrow_mut(|d| d.dma_avail = 96);
    let mut out = [counters::FullSnapshot::default(); 2];
    let (mut count, mut overflow) = (0, 0);
    assert_eq!(
        unsafe {
            counters::rupti_pm_stream_drain(
                0,
                out.as_mut_ptr(),
                out.len(),
                &mut count,
                &mut overflow,
            )
        },
        0
    );
    assert_eq!((count, overflow), (1, 0));
    counters::check_busy_peaks(0, [0, 32 * 1_917_000_000]);
    DRIVER.with_borrow(|d| assert!(!d.attributes.contains(&37)));
    assert_eq!(counters::rupti_pm_stream_stop(0), 0);
    assert_eq!(counters::rupti_pm_auto_close(0), 0);
    let d = DRIVER.take();
    assert!(d.writes.contains(&(0x0042_440c, 0x3000_6f6f)));
    assert!(!d.writes.iter().any(|&(off, _)| off == 0x424304));
    assert!(d.writes.contains(&(0x1c6350, 0x21)));
    assert!(d.writes.contains(&(0x1c6378, 0)));
    assert!(!d
        .writes
        .iter()
        .any(|&(off, _)| matches!(off, 0x140350|0x140550|0x240000..=0x2401ff|0x200200..=0x2003ff)));
    assert!(!d.writes.iter().any(|&(off, _)| off == 0x0008_79e0));
}

fn check_cuda_reply(key: i32, rc: i32, value: i32, expected: i32) {
    DRIVER.replace(Driver {
        cuda_reply: Some((key, rc, value)),
        card_info: true,
        ..Default::default()
    });
    assert_eq!(counters::rupti_pm_auto_open(0), expected);
    if expected == 0 {
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
    }
    let d = DRIVER.take();
    assert_eq!(d.lib_closes, 1);
    assert_eq!(d.freed, 1);
    if expected == 0 {
        assert_eq!(d.card_queries, 1);
        assert!(d.calls.contains(&0x205));
        assert_eq!(d.opened.len(), 3); // control, GPU and mapping control
    } else {
        assert_eq!(d.card_queries, 0);
        assert!(d.calls.is_empty());
        assert_eq!(d.opened.len(), 1); // control only
        assert_eq!(d.closed, d.opened);
    }
}

#[test]
fn cuda_errors_stop_before_enumeration() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for key in [0, 50, 33, 34] {
        for rc in [100, 101] {
            check_cuda_reply(key, rc, 0, -19);
        }
        for rc in [1, 2, 999] {
            check_cuda_reply(key, rc, 0, -5);
        }
    }
    for key in [50, 33, 34] {
        check_cuda_reply(key, 0, -1, -5);
    }
    for key in [33, 34] {
        check_cuda_reply(key, 0, 65536, -5);
    }
}

#[test]
fn cuda_pci_must_match_when_available() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    DRIVER.replace(Driver {
        cuda_reply: Some((33, 0, 0)),
        card_info: true,
        ..Default::default()
    });
    assert_eq!(counters::rupti_pm_auto_open(0), -19);
    let d = DRIVER.take();
    assert_eq!(d.card_queries, 1);
    assert!(d.calls.is_empty());
    assert_eq!(d.opened.len(), 1);
    assert_eq!(d.closed, d.opened);
    check_cuda_reply(33, 0, 42, 0);
}

#[test]
fn cuda_lifecycle_errors_allow_physical_order() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for key in [0, 50, 33, 34] {
        for rc in [3, 4] {
            check_cuda_reply(key, rc, 0, 0);
        }
    }
}

#[test]
fn card_info_operational_errors_stop_before_legacy_ids() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for (interruptions, card_error, expected) in [
        (0, -12, -12),
        (0, -13, -13),
        (0, -5, -5),
        (0, 1, -5),
        (0, isize::MIN, -5),
        (64, 0, -4),
    ] {
        DRIVER.replace(Driver {
            card_info: true,
            interruptions,
            card_error,
            ..Default::default()
        });
        assert_eq!(counters::rupti_pm_auto_open(0), expected);
        let d = DRIVER.take();
        assert_eq!(d.card_queries, interruptions.max(1));
        assert!(d.calls.is_empty());
        assert_eq!(d.opened.len(), 1);
        assert_eq!(d.closed, d.opened);
        assert_eq!(d.freed, 1);
    }
}

#[test]
fn auto_open_card_minor_differs_from_instance() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for interruptions in [0, 1] {
        DRIVER.replace(Driver {
            card_info: true,
            interruptions,
            ..Default::default()
        });
        assert_eq!(counters::rupti_pm_auto_open(0), 0);
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
        let d = DRIVER.take();
        assert_eq!(d.card_queries, interruptions + 1);
        assert!(!d.calls.contains(&0x201));
        assert!(d.calls.contains(&0x205));
        assert_eq!(d.freed, 1);
    }
}

#[test]
fn auto_setup_and_rollback() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for mode in 0..=4 {
        DRIVER.replace(Driver {
            card_info: true,
            mode,
            extra_pools: matches!(mode, 0 | 2 | 4),
            ..Default::default()
        });
        let rc = counters::rupti_pm_auto_open(0);
        assert_eq!(rc, if mode == 4 { -71 } else { 0 });
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
        let d = DRIVER.take();
        assert_eq!(d.freed, 1);
        assert!(d.calls.contains(&0xb0cc0108));
        if mode == 4 {
            assert!(d.credits.is_empty());
            continue;
        }
        let expected = match mode {
            1 | 3 => vec![16; 10],
            2 => vec![40, 40, 40, 40, 26, 26, 26, 26, 16, 16],
            _ => vec![40, 40, 40, 40, 40, 40, 40, 40, 16, 16],
        };
        assert_eq!(d.credits, expected);
        assert!(!d.writes.contains(&(0x2b111c, 1)));
        assert_eq!(d.writes.last(), Some(&(0x24c09c, 0)));
    }
}

#[test]
fn profiles_and_writes() {
    use Variant::*;
    let r = profiler::Rm {
        fd: 4,
        client: 1,
        parent: 2,
        object: 3,
    };
    let p = ChipProfile {
        first: 0,
        read_end: 0x500000,
        write_end: 0x500000,
    };
    for (arch, imp, expected, enable) in [
        (0x140, 0, Volta, 1),
        (0x160, 0, Turing, 1),
        (0x170, 0, Ampere, 1),
        (0x180, 0, Hopper, 1),
        (0x190, 0, Ada, 1),
        (0x1a0, 3, Gb100, 15),
        (0x1b0, 2, Gb202, 1),
        (0x1b0, 11, Gb20b, 11),
    ] {
        let v = variant(arch, imp).unwrap();
        assert_eq!(
            std::mem::discriminant(&v),
            std::mem::discriminant(&expected)
        );
        assert_eq!(register_family(arch), Some(arch >= 0x1a0));
        let bases = pmm_domains(v).unwrap();
        if arch < 0x1a0 || imp == 11 {
            assert_eq!(
                bases,
                if arch == 0x180 {
                    [0x180a00, 0x181c00, 0x200800, 0x260000]
                } else {
                    [0x180400, 0x181000, 0x200200, 0x240000]
                }
            );
        }
        let mut top = Topology {
            architecture: arch,
            implementation: imp,
            max_tpc: 6,
            gpcs: 4,
            sms: 48,
            ..Default::default()
        };
        top.counts[..4].fill(6);
        top.masks[..4].fill(63);
        assert_eq!(
            unsafe { profiler::rupti_pc_program_topology(&r, &p, &top) },
            0
        );
        let ops = DRIVER.take().writes;
        assert_eq!(
            ops.last(),
            Some(&(
                if arch < 0x1a0 && arch != 0x180 {
                    0x419bdc
                } else {
                    0x4243dc
                },
                enable
            ))
        );
        if imp == 11 {
            assert!(!ops.iter().any(|&(a, _)| (0x204a00..0x204c00).contains(&a)));
        }
        let mut profile = [0; 9];
        assert_eq!(
            unsafe { profiler::rupti_pm_program(&r, &p, &top, &mut profile) },
            0
        );
        assert_eq!(DRIVER.take().writes.len(), if imp == 11 { 18 } else { 36 });
        assert_eq!(Some(profile), pmm_counter_profile(v));
        assert_eq!(unsafe { profiler::rupti_pm_stream_enable(&r, &p, &top) }, 0);
        assert_eq!(
            DRIVER.take().writes.len(),
            if arch < 0x1a0 && arch != 0x180 { 1 } else { 3 }
        );
    }
    assert!(register_family(0x150).is_none());
}

#[test]
fn hopper_gh100_max_tpc_9_pc_program() {
    let r = profiler::Rm {
        fd: 4,
        client: 1,
        parent: 2,
        object: 3,
    };
    let p = ChipProfile {
        first: 0,
        read_end: 0x500000,
        write_end: 0x500000,
    };
    // Live GH100 topology: arch=0x180, impl=0, max_tpc=9, 7 GPCs (mask 0xbf).
    let mut top = Topology {
        architecture: 0x180,
        implementation: 0,
        max_tpc: 9,
        gpcs: 7,
        sms: 126,
        ..Default::default()
    };
    top.counts[..7].fill(9);
    top.masks[..7].fill(0x1ff);
    assert_eq!(
        unsafe { profiler::rupti_pc_program_topology(&r, &p, &top) },
        0
    );
    let ops = DRIVER.take().writes;
    assert_eq!(ops.last(), Some(&(0x4243dc, 1)));
    // Verify SM0 and SM1 bases across all 9 TPCs of GPC 0 are disjoint.
    for t in 0..9u32 {
        let sm0 = sm_base_for(Variant::Hopper, 0, t, 0, 9, 9).unwrap();
        let sm1 = sm_base_for(Variant::Hopper, 0, t, 1, 9, 9).unwrap();
        assert_eq!(sm0, 0x180a00 + t * 0x200);
        assert_eq!(sm1, 0x181c00 + t * 0x200);
        assert!(ops.iter().any(|&(off, _)| off == sm0 + 0x128));
        assert!(ops.iter().any(|&(off, _)| off == sm1 + 0x128));
    }
    // Hopper capacity is 9; max_tpc=10 must be rejected.
    assert!(sm_base_for(Variant::Hopper, 0, 0, 0, 1, 10).is_none());
}

#[test]
fn ring_and_metrics() {
    let r = SampleRing {
        read: 2,
        overflow: false,
    }
    .catch_up(7, 3);
    assert_eq!((r.read, r.overflow), (4, true));
    assert!(r.catch_up(7, 3).overflow);
    assert_eq!(SampleRing::index(u64::MAX, 4), 3);
    let evaluate = |metric, d: &[u32; 20], warps, ns, parts| {
        eval_metric_with_peaks(metric, d, warps, ns, parts, 10_000_000, 20_000_000)
    };
    for metric in 0..35 {
        let mask = rupti::pma::metric_slot_mask(metric);
        assert!(mask > 0 && mask <= rupti::cupti_ops::PM_ALL_METRICS);
        for parts in [0u32, 1, 2, u32::MAX] {
            let (num, den) = evaluate(metric, &[u32::MAX; 20], u32::MAX, 100_000, parts);
            // Sector rates reach u32::MAX * 32 * 1e9 (~2^67) in u128.
            assert!(den > 0 && num < 1 << 70);
            if metric < 23 || metric >= 31 {
                assert!(num < 1 << 40);
            }
            let (onum, oden) = evaluate(metric, &[u32::MAX; 20], u32::MAX, u64::MAX, parts);
            assert!(oden > 0 && onum < 1 << 70);
        }
        let (znum, zden) = evaluate(metric, &[0; 20], 64, 100_000, 2);
        assert!(znum == 0 && zden > 0);
        if metric >= 23 {
            assert_eq!(evaluate(metric, &[u32::MAX; 20], 64, 0, 2), (0, 1));
        }
    }
    assert_eq!(rupti::pma::metric_slot_mask(35), 0);
    assert_eq!(evaluate(35, &[u32::MAX; 20], 64, 100_000, 1), (0, 1));
}

#[test]
fn counter_discovery_before_init() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for card_info in [true, false] {
        for probe_error in [13, 5, 4] {
            DRIVER.replace(Driver {
                card_info,
                two_gpus: probe_error != 4,
                probe_error,
                ..Default::default()
            });
            let rc = counters::rupti_pm_auto_open(0);
            if !card_info {
                assert_eq!(rc, -19);
                let d = DRIVER.take();
                assert!(d.calls.is_empty() && d.probes.is_empty() && d.minors.is_empty());
                assert_eq!(d.opened, d.closed);
                continue;
            }
            if probe_error == 4 {
                assert_eq!(rc, 0);
                assert_eq!(counters::rupti_pm_auto_close(0), 0);
            } else {
                assert_eq!(rc, -probe_error);
            }
            let d = DRIVER.take();
            if probe_error == 4 {
                assert_eq!(d.probes, [0, 0]);
                assert_eq!(d.minors, [0]);
            } else {
                assert_eq!(d.probes, [0]);
                assert!(d.minors.is_empty());
            }
            assert_eq!(d.opened.len(), d.closed.len());
        }
        for (two_gpus, ordinal, visible, order, expected) in [
            (false, 0, None, None, Some(17)),
            (false, 0, Some(test_cstr!("1")), None, None),
            (false, 0, None, Some(test_cstr!("PCI_BUS_ID")), Some(17)),
            (true, 0, None, None, None),
            (true, 1, None, None, None),
            (true, 0, Some(test_cstr!("1")), None, None),
            (true, 0, None, Some(test_cstr!("FASTEST_FIRST")), None),
            (
                true,
                0,
                Some(test_cstr!("0,0")),
                Some(test_cstr!("PCI_BUS_ID")),
                None,
            ),
            (
                true,
                1,
                Some(test_cstr!("0,0")),
                Some(test_cstr!("PCI_BUS_ID")),
                None,
            ),
            (
                true,
                0,
                Some(test_cstr!("0,0,foo")),
                Some(test_cstr!("PCI_BUS_ID")),
                None,
            ),
            (
                true,
                0,
                Some(test_cstr!("0,foo")),
                Some(test_cstr!("PCI_BUS_ID")),
                Some(18),
            ),
            (
                true,
                1,
                Some(test_cstr!("0,foo")),
                Some(test_cstr!("PCI_BUS_ID")),
                None,
            ),
            (
                true,
                0,
                Some(test_cstr!("0,99")),
                Some(test_cstr!("PCI_BUS_ID")),
                Some(18),
            ),
            (
                true,
                1,
                Some(test_cstr!("0,99")),
                Some(test_cstr!("PCI_BUS_ID")),
                None,
            ),
            (
                true,
                0,
                Some(test_cstr!("1,0,1")),
                Some(test_cstr!("PCI_BUS_ID")),
                None,
            ),
            (
                true,
                1,
                Some(test_cstr!("1,0,1")),
                Some(test_cstr!("PCI_BUS_ID")),
                None,
            ),
            (
                true,
                2,
                Some(test_cstr!("1,0,1")),
                Some(test_cstr!("PCI_BUS_ID")),
                None,
            ),
            (
                true,
                0,
                Some(test_cstr!("")),
                Some(test_cstr!("PCI_BUS_ID")),
                None,
            ),
            (
                true,
                0,
                Some(test_cstr!("2,0")),
                Some(test_cstr!("PCI_BUS_ID")),
                None,
            ),
            (
                true,
                1,
                Some(test_cstr!("2,0")),
                Some(test_cstr!("PCI_BUS_ID")),
                None,
            ),
            (true, 0, None, Some(test_cstr!("PCI_BUS_ID")), Some(18)),
            (
                true,
                0,
                Some(test_cstr!("1")),
                Some(test_cstr!("PCI_BUS_ID")),
                Some(17),
            ),
        ] {
            DRIVER.replace(Driver {
                card_info,
                two_gpus,
                visible,
                order,
                cuda_reply: Some((0, 3, 0)),
                ..Default::default()
            });
            let expected = if card_info { expected } else { None };
            assert_eq!(
                counters::rupti_pm_auto_open(ordinal),
                if expected.is_some() { 0 } else { -19 }
            );
            if expected.is_some() {
                assert_eq!(counters::rupti_pm_auto_close(ordinal), 0);
            }
            let d = DRIVER.take();
            if card_info {
                assert_eq!(d.probes, &[17, 18][..if two_gpus { 2 } else { 1 }]);
            } else {
                assert!(d.probes.is_empty());
            }
            assert!(!d.calls.contains(&0x201));
            assert_eq!(d.minors, expected.as_slice());
            assert_eq!(d.opened.len(), d.closed.len());
            assert_eq!(d.freed, 1);
        }
    }
}

#[test]
fn counter_requires_unique_pci_match() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for ordinal in 0..2 {
        DRIVER.replace(Driver {
            card_info: true,
            two_gpus: true,
            tied_keys: true,
            order: Some(test_cstr!("PCI_BUS_ID")),
            cuda_reply: Some((0, 3, 0)),
            ..Default::default()
        });
        assert_eq!(counters::rupti_pm_auto_open(ordinal), -19);
        let d = DRIVER.take();
        assert_eq!(d.probes, [17, 18]);
        assert!(d.minors.is_empty() && d.calls.is_empty());
        assert_eq!(d.opened, d.closed);
    }
    for (card_info, duplicate, bus, pci_error_id, info_error, rc) in [
        (true, true, 42, 0, 0, -19),
        (false, true, 42, 0, 0, -19),
        (false, false, 2, 3, 0, 0x56),
        (false, false, 42, 4, 0, 0x56),
        (false, false, 42, 0, 0x42, 0x42),
        (false, false, 0, 0, 0, -19),
        (false, false, 2, 0, 0, 0),
        (true, false, 2, 0, 0, 0),
    ] {
        DRIVER.replace(Driver {
            card_info,
            two_gpus: true,
            duplicate,
            pci_error_id,
            info_error,
            visible: Some(test_cstr!("")),
            cuda_reply: Some((33, 0, bus)),
            ..Default::default()
        });
        assert_eq!(counters::rupti_pm_auto_open(0), rc);
        if rc == 0 {
            assert_eq!(counters::rupti_pm_auto_close(0), 0);
        }
        let d = DRIVER.take();
        assert!(d.probes.is_empty());
        if pci_error_id == 3 {
            assert_eq!(d.calls, [0x201, 0x21b]);
        } else if !card_info {
            assert!(d.calls.starts_with(&[0x201, 0x21b, 0x21b]));
        }
        assert_eq!(d.calls.contains(&0x205), rc == 0 || info_error != 0);
        if card_info && rc == 0 {
            assert_eq!(d.minors, [18]);
        } else {
            assert!(d.minors.is_empty());
        }
        assert_eq!(d.opened.len(), d.closed.len());
        assert_eq!(d.freed, 1);
    }
}

#[test]
fn failed_rm_release_resumes_at_the_failed_command() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    let stages = [0xb0cc0108, 0xb0cc0104, 0xb0cc0102, 0xb0cc0106, 0xb0cc0302];
    for (i, &cmd) in stages.iter().enumerate() {
        DRIVER.replace(Driver {
            card_info: true,
            mode: 1,
            arch: 0x180,
            ..Default::default()
        });
        assert_eq!(counters::rupti_pm_auto_open(0), 0);
        DRIVER.with_borrow_mut(|d| d.fail_release = cmd);
        assert_eq!(counters::rupti_pm_auto_close(0), 0x51);
        DRIVER.with_borrow(|d| assert_eq!(d.freed, 0));
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
        let d = DRIVER.take();
        let observed: Vec<_> = d.calls.into_iter().filter(|x| stages.contains(x)).collect();
        assert_eq!(observed, [&stages[..=i], &stages[i..]].concat());
        assert_eq!(d.freed, 1);
    }
}

#[test]
fn mapped_budget_and_router_identity() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    // Pool 9 also exists for GPCs. Pool 7 is capped at 16 for FBP.
    for (id, total, expected, fbp) in [
        (9, 160, -28, 3),
        (9, 330, 0, 3),
        (7, 330, -28, 16),
        (7, 343, 0, 16),
        (6, 343, -71, 0),
    ] {
        DRIVER.replace(Driver {
            card_info: true,
            arch: 0x180,
            extra_pools: true,
            pool_caps: (3, 7),
            fbp_mapping: Some(id),
            total,
            ..Default::default()
        });
        assert_eq!(counters::rupti_pm_auto_open(0), expected);
        assert_eq!(counters::rupti_pm_auto_close(0), 0);
        let d = DRIVER.take();
        if expected != 0 {
            assert!(d.credit_requests.is_empty());
        } else {
            assert_eq!(&d.credits[..8], &[40; 8]);
            assert_eq!(&d.credits[8..], &[fbp, 7]);
            assert_eq!(u32::from(d.credits.iter().sum::<u16>()), total);
        }
    }
}

#[test]
fn peripheral_counts_gate_advertisement_and_writes() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for (fb_counts, fbp_mask, integrated, absent) in [
        ([0, 8, 16], 1, false, 0x60c),
        ([1, 0, 16], 1, false, 0x608),
        ([1, 8, 0], 1, false, 4),
        ([8, 8, 16], 1, false, 0x60c),
        ([1, 8, 16], 2, false, 0x60c),
        ([1, 8, 16], 1, true, 0x6608),
    ] {
        DRIVER.replace(Driver {
            card_info: true,
            arch: 0x180,
            mode: 1,
            fb_counts,
            fbp_mask,
            integrated,
            cuda_reply: Some((36, 0, 1)),
            ..Default::default()
        });
        let mut peaks = [0; 3];
        assert_eq!(
            unsafe { counters::rupti_pm_auto_open_peaks(0, &mut peaks) },
            0
        );
        assert_eq!(
            counters::rupti_pm_supported_counters(0, peaks[2]),
            0x66ff & !absent
        );
        let before = DRIVER.with_borrow(|d| d.writes.len());
        assert_eq!(
            counters::rupti_pm_stream_start_gen(0, 100_000, peaks[2], absent as u32),
            -95
        );
        DRIVER.with_borrow(|d| assert_eq!(d.writes.len(), before));
        assert_eq!(
            counters::rupti_pm_stream_start_gen(0, 100_000, peaks[2], 0x660d & !absent as u32),
            0
        );
        assert_eq!(counters::rupti_pm_auto_close_gen(0, peaks[2]), 0);
        let d = DRIVER.take();
        for (bit, base) in [(8, 0x200800), (4, 0x200c00), (0x2000, 0x260000)] {
            assert_eq!(
                d.writes
                    .iter()
                    .any(|&(off, _)| (base..base + 0x130).contains(&off)),
                absent & bit == 0
            );
        }
    }
}

#[test]
fn partitioned_stream_sums_sparse_and_idle_tpcs() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for (arch, gpc_mask, first_gpc_mask, tpcs) in [
        (0x180, 0x3b, 0x105, 39u32),
        (0x180, 0xff, 0x105, 66),
        (0x1a0, 0xff, 0x305, 74),
        (0x1a0, 0xff, 0x3ff, 80),
    ] {
        let mut packets = vec![];
        for seq in 1..=2 {
            packets.push(trigger(seq));
            for t in (0..tpcs).rev() {
                let work = if t < 3 { seq * (t + 1) } else { 0 };
                let sm0 = [100, 0x0601_f500, work * 2, work, 0, 0, seq, 0];
                let sm1 = [100, 0x0601_f600, work, work, work, work, seq, 0];
                packets.extend(if t % 2 == 0 { [sm0, sm1] } else { [sm1, sm0] });
            }
        }
        packets.push(trigger(3));
        DRIVER.replace(Driver {
            card_info: true,
            mode: 1,
            arch,
            gpc_mask,
            first_gpc_mask,
            dma_packets: packets,
            ..Default::default()
        });
        let mut peaks = [0; 3];
        assert_eq!(
            unsafe { counters::rupti_pm_auto_open_peaks(0, &mut peaks) },
            0
        );
        assert_eq!(
            counters::rupti_pm_stream_start_gen(0, 100_000, peaks[2], 0x71),
            0
        );
        let mut bases = counters::armed_bases();
        assert_eq!(bases.len(), 2 * tpcs as usize);
        bases.sort_unstable();
        assert!(bases.windows(2).all(|w| w[1] >= w[0] + 0x130));
        DRIVER.with_borrow_mut(|d| {
            assert!(!d
                .writes
                .iter()
                .any(|(off, _)| matches!(off, 0x424304 | 0x419b04)));
            d.dma_avail = d.dma_packets.len() as u64 * 32;
        });
        let mut out = [counters::FullSnapshot::default(); 3];
        assert_eq!(drain_generation(peaks[2], &mut out), (0, 2, 0));
        for (s, weight) in out.iter().zip([1, 3]) {
            assert_eq!(s.reserved, tpcs);
            assert_eq!(s.words[4], if weight == 1 { 100 } else { 200 } * tpcs);
            assert_eq!(
                (s.words[0], s.words[5], s.words[6]),
                (6 * weight, 24 * weight, 12 * weight)
            );
        }
        let delta = std::array::from_fn(|i| out[1].words[i].wrapping_sub(out[0].words[i]));
        for (id, num, den) in [(21, 1200, 100), (22, 4800, 400)] {
            let value = rupti::pma::eval_formula(id, &delta, 64, 1, out[1].reserved, 0, 0);
            assert_eq!(value, (num, den * u128::from(tpcs)));
        }
        if tpcs == 80 {
            // Two batches succeed before the last one fails. Retrying
            // shutdown must still cover every bank, including the first.
            let journal = counters::armed_bases();
            DRIVER.with_borrow_mut(|d| d.reject_write = Some(journal[0] + 0x108));
            assert_ne!(counters::rupti_pm_stream_stop_gen(0, peaks[2]), 0);
            assert_eq!(counters::armed_bases(), journal);
            DRIVER.with_borrow_mut(|d| {
                assert_ne!(d.registers[&(journal[0] + 0x108)], 0);
                assert_eq!(d.registers[&(journal[159] + 0x108)], 0);
                d.reject_write = None;
                d.writes.clear();
            });
        }
        assert_eq!(counters::rupti_pm_stream_stop_gen(0, peaks[2]), 0);
        DRIVER.with_borrow(|d| {
            for b in bases {
                if tpcs == 80 {
                    assert!(d.writes.contains(&(b + 0x108, 0)));
                }
                assert_eq!(
                    (d.registers[&(b + 0x9c)], d.registers[&(b + 0x108)]),
                    (0, 0)
                );
            }
        });
        assert_eq!(counters::rupti_pm_auto_close_gen(0, peaks[2]), 0);
    }
}

#[test]
fn incomplete_tick_at_read_boundary_is_acknowledged_as_a_gap() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    DRIVER.replace(Driver {
        card_info: true,
        arch: 0x180,
        mode: 1,
        gpc_mask: 1,
        tpc_mask: 3,
        dma_packets: vec![trigger(1), [100, 0x0601_f500, 1, 1, 0, 0, 1, 0], trigger(2)],
        ..Default::default()
    });
    let mut peaks = [0; 3];
    assert_eq!(
        unsafe { counters::rupti_pm_auto_open_peaks(0, &mut peaks) },
        0
    );
    assert_eq!(
        counters::rupti_pm_stream_start_gen(0, 100_000, peaks[2], 1),
        0
    );
    let mut out = [counters::FullSnapshot::default(); 2];
    DRIVER.with_borrow_mut(|d| d.dma_avail = 64);
    assert_eq!(drain_generation(peaks[2], &mut out), (0, 0, 0));
    DRIVER.with_borrow_mut(|d| d.dma_avail = 32);
    assert_eq!(drain_generation(peaks[2], &mut out), (-11, 0, 0));
    assert_eq!(drain_generation(peaks[2], &mut out), (0, 0, 1));
    assert_eq!(counters::rupti_pm_auto_close_gen(0, peaks[2]), 0);
}

#[test]
fn last_partition_error_rolls_back_all_banks_and_muxes() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    let mut bases = Vec::new();
    let mut muxes = Vec::new();
    for g in 0..8 {
        for (local, phys) in (0..9)
            .filter(|t| g != 0 || 0x105 & (1 << t) != 0)
            .enumerate()
        {
            bases.push(pmm_stream_unit(Variant::Hopper, g, phys, 0).unwrap().0);
            muxes.push(
                pmm_tpc_mux_write(Variant::Hopper, g, local as u32, 0)
                    .unwrap()
                    .0,
            );
        }
    }
    assert_eq!(bases.len(), 66);
    for reply in [Err(-16), Ok(28)] {
        DRIVER.replace(Driver {
            card_info: true,
            mode: 1,
            arch: 0x180,
            first_gpc_mask: 0x105,
            ..Default::default()
        });
        let mut peaks = [0; 3];
        assert_eq!(
            unsafe { counters::rupti_pm_auto_open_peaks(0, &mut peaks) },
            0
        );
        DRIVER.with_borrow_mut(|d| {
            for &off in &muxes {
                d.registers.insert(off, 0x1515_0000 | off);
            }
            d.writes.clear();
            d.committed_program_reply = Some((bases[65] + 0x108, reply));
        });
        assert_eq!(
            counters::rupti_pm_stream_start_gen(0, 100_000, peaks[2], 1),
            reply.err().unwrap_or(-5) as i32
        );
        assert_eq!(counters::stream_state(), (false, 0));
        DRIVER.with_borrow(|d| {
            assert!(!d.writes.contains(&(0x24aafc, 1)));
            for b in &bases {
                assert_eq!(
                    (d.registers[&(b + 0x9c)], d.registers[&(b + 0x108)]),
                    (0, 0)
                );
            }
            let writes: Vec<_> = d
                .writes
                .iter()
                .filter_map(|(off, _)| muxes.contains(off).then_some(*off))
                .collect();
            assert!(writes.iter().eq(muxes.iter().chain(muxes.iter().rev())));
            for &off in &muxes {
                assert_eq!(d.registers[&off], 0x1515_0000 | off);
            }
        });
        assert_eq!(counters::rupti_pm_auto_close_gen(0, peaks[2]), 0);
    }
}

// The same RM fixture backs the native test and the two CUPTI profiles.
// Only the first TPC reports in the first session. The replacement has
// two complete ticks, each contributing 5 active cycles per TPC.
#[cfg_attr(cupti_fixture, no_mangle)]
pub extern "C" fn hopper_tail_setup() {
    let mut packets = vec![trigger(1), [100, 0x0601_f500, 1, 1, 0, 0, 1, 0]];
    for seq in 2..=3 {
        packets.push(trigger(seq));
        packets.extend([[100, 0x0601_f500, 1, 5, 0, 0, seq, 0]; 2]);
    }
    packets.push(trigger(4));
    DRIVER.replace(Driver {
        card_info: true,
        arch: 0x180,
        mode: 1,
        gpc_mask: 1,
        tpc_mask: 3,
        dma_packets: packets,
        ..Default::default()
    });
}

#[cfg_attr(cupti_fixture, no_mangle)]
pub extern "C" fn hopper_tail_publish(replacement: bool) {
    assert_eq!(counters::armed_bases().len(), 2);
    DRIVER.with_borrow_mut(|d| {
        assert_eq!(d.dma_consumed, if replacement { 64 } else { 0 });
        d.dma_avail = if replacement { 7 * 32 } else { 64 };
    });
}

#[test]
fn stopped_incomplete_tick_reports_gap_and_allows_restart() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    for detailed in [false, true] {
        hopper_tail_setup();
        let mut peaks = [0; 3];
        assert_eq!(
            unsafe { counters::rupti_pm_auto_open_peaks(0, &mut peaks) },
            0
        );
        let generation = peaks[2];
        let start = || counters::rupti_pm_stream_start_gen(0, 100_000, generation, 1);
        assert_eq!(start(), 0);
        hopper_tail_publish(false);
        assert_eq!(counters::rupti_pm_stream_stop_gen(0, generation), 0);
        let mut out = [counters::FullSnapshot::default(); 2];
        if detailed {
            let (mut count, mut status) = (1, 0);
            let rc = unsafe {
                counters::rupti_pm_stream_drain_status_gen(
                    0,
                    generation,
                    out.as_mut_ptr(),
                    out.len(),
                    &mut count,
                    &mut status,
                    std::ptr::null_mut(),
                )
            };
            assert_eq!((rc, count, status), (0, 0, counter_ops::TERMINAL_GAP));
        } else {
            assert_eq!(drain_generation(generation, &mut out), (0, 0, 1));
        }
        let acc = counters::stream_acc();
        assert!(!acc.has_pending && !acc.tail_pending && !acc.overflow_pending);
        assert_eq!(start(), 0);
        hopper_tail_publish(true);
        assert_eq!(drain_generation(generation, &mut out), (0, 2, 0));
        assert_eq!(out[1].words[0] - out[0].words[0], 10);
        assert_eq!(counters::rupti_pm_auto_close_gen(0, generation), 0);
    }
}

#[test]
fn elapsed_only_gb100_ignores_warp_overflow() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    let mut packets = vec![trigger(1)];
    packets.extend([[2_000_000, 0x0601_f500, 64_000_000, 0, 0, 0, 1, 0]; 80]);
    DRIVER.replace(Driver {
        card_info: true,
        arch: 0x1a0,
        mode: 1,
        gpc_mask: 0xff,
        first_gpc_mask: 0x3ff,
        dma_packets: packets,
        ..Default::default()
    });
    let mut peaks = [0; 3];
    assert_eq!(
        unsafe { counters::rupti_pm_auto_open_peaks(0, &mut peaks) },
        0
    );
    let generation = peaks[2];
    assert_eq!(
        counters::rupti_pm_stream_start_gen(0, 1_000_000, generation, 0x10),
        0
    );
    assert_eq!(counters::armed_bases().len(), 80);
    DRIVER.with_borrow_mut(|d| d.dma_avail = 81 * 32);
    assert_eq!(counters::rupti_pm_stream_stop_gen(0, generation), 0);
    let mut out = [counters::FullSnapshot::default(); 2];
    assert_eq!(drain_generation(generation, &mut out), (0, 1, 0));
    assert_eq!((out[0].reserved, out[0].words[4]), (80, 160_000_000));
    assert_eq!(out[0].words[6], 5_120_000_000u64 as u32);
    assert_eq!(counters::rupti_pm_auto_close_gen(0, generation), 0);
}

#[test]
fn reprogram_pending_mux_does_not_duplicate_dirty_count() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    DRIVER.replace(Driver {
        card_info: true,
        arch: 0x180,
        mode: 1,
        gpc_mask: 1,
        tpc_mask: 3,
        ..Default::default()
    });
    let mut peaks = [0; 3];
    assert_eq!(
        unsafe { counters::rupti_pm_auto_open_peaks(0, &mut peaks) },
        0
    );
    assert_eq!(
        counters::rupti_pm_stream_start_gen(0, 100_000, peaks[2], 1),
        0
    );
    counters::reprogram_muxes();
    assert_eq!(counters::rupti_pm_auto_close_gen(0, peaks[2]), 0);
}

#[cfg(test)]
fn pack_pc_packet(tpc: u32, dropped: bool, payload: &[u8]) -> [u32; 8] {
    assert!(payload.len() <= 28);
    let mut raw = [0u8; 32];
    let hdr = (payload.len() as u32 & 31)
        | ((tpc & 255) << 8)
        | (((tpc >> 8) & 7) << 25)
        | if dropped { 0x1000_0000 } else { 0 };
    raw[4..8].copy_from_slice(&hdr.to_le_bytes());
    for (j, &b) in payload.iter().enumerate() {
        raw[if j < 4 { j } else { j + 4 }] = b;
    }
    let mut words = [0u32; 8];
    for (i, w) in words.iter_mut().enumerate() {
        *w = u32::from_le_bytes([raw[i * 4], raw[i * 4 + 1], raw[i * 4 + 2], raw[i * 4 + 3]]);
    }
    words
}

#[cfg(test)]
fn encode_ampere_sample(pc_aligned: u64, key: u8, wave: u8, active: bool) -> [u8; 8] {
    assert_eq!(pc_aligned & 0xf, 0);
    let x = ((pc_aligned >> 4) & 0x1fff_ffff_ffff)
        | ((u64::from(key) & 31) << 45)
        | ((u64::from(wave) & 63) << 50)
        | if active { 1u64 << 62 } else { 0 };
    x.to_le_bytes()
}

#[cfg(test)]
fn encode_blackwell_sample(pc_aligned: u64, key: u8, wave: u8, active: bool) -> [u8; 9] {
    assert_eq!(pc_aligned & 0xf, 0);
    let x = (u64::from(key) & 63)
        | ((u64::from(wave >> 4) & 3) << 6)
        | (((pc_aligned >> 4) & 0x1f_ffff_ffff_ffff) << 8);
    let y = ((wave & 0x0f) << 4) | if active { 8 } else { 0 };
    let mut out = [0u8; 9];
    out[..8].copy_from_slice(&x.to_le_bytes());
    out[8] = y;
    out
}

#[test]
fn pc_stream_hopper_gh100_end_to_end() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    let s1 = encode_ampere_sample(0x1000_0040, 18, 7, true); // reason 1 (selected)
    let s2 = encode_ampere_sample(0x1000_0080, 9, 12, false); // reason 4 (long_scoreboard)
    let s3 = encode_ampere_sample(0x1000_00c0, 12, 3, true); // reason 8 (math_pipe)
    let mut p1_bytes = [0u8; 16];
    p1_bytes[..8].copy_from_slice(&s1);
    p1_bytes[8..16].copy_from_slice(&s2);
    let pkt1 = pack_pc_packet(0, false, &p1_bytes);
    let pkt2 = pack_pc_packet(5, true, &s3);

    DRIVER.replace(Driver {
        card_info: true,
        arch: 0x180,
        impl_id: 0x0,
        mode: 1,
        gpc_mask: 0x7f, // 7 GPCs (GH100)
        tpc_mask: 0x1ff, // 9 TPCs/GPC
        max_tpc_val: 9,
        dma_packets: vec![pkt1, pkt2],
        ..Default::default()
    });

    assert_eq!(pc_stream_ffi::rupti_pc_stream_open(0, 0), 0);
    assert_eq!(pc_stream_ffi::rupti_pc_stream_start(0), 0);

    DRIVER.with_borrow_mut(|d| {
        assert!(d.calls.contains(&0xb0cc010b), "missing RESERVE_PC_SAMPLER");
        assert!(
            d.writes.contains(&(0x4243dc, 1)),
            "missing Hopper GR PC enable 0x4243dc=1"
        );
        assert!(
            d.writes.iter().any(|&(off, _)| off == 0x24ab38),
            "missing Hopper PMASYS config 0x24ab38"
        );
        assert!(
            d.writes.iter().any(|&(off, _)| off == 0x24aa20),
            "missing Hopper PMASYS router 0x24aa20"
        );
        assert!(
            d.writes.iter().any(|&(off, _)| off == 0x180b28),
            "missing GPC0 PC router 0x180a00"
        );
        assert!(
            d.writes.iter().any(|&(off, _)| off == 0x188b28),
            "missing GPC1 +0x8000 stride 0x188a00"
        );
        assert!(
            d.writes.iter().any(|&(off, _)| off == 0x181d28),
            "missing TPC0 PC reg 0x181c00"
        );
        for &(off, _) in &d.writes {
            assert!(
                !(0x419800..=0x419fff).contains(&off),
                "unexpected pre-Hopper GR write {off:#x}"
            );
            assert!(
                !(0x244000..=0x244fff).contains(&off),
                "unexpected pre-Hopper PMA write {off:#x}"
            );
            assert!(
                !(0x24a600..=0x24a6ff).contains(&off),
                "unexpected legacy PMASYS write {off:#x}"
            );
        }
        d.dma_avail = 64;
    });

    let mut out = [pc::Sample::default(); 8];
    let mut count = 0usize;
    let mut dropped = 0u64;
    let mut overflow = -1i32;
    assert_eq!(
        unsafe {
            pc_stream_ffi::rupti_pc_stream_drain(
                0,
                out.as_mut_ptr(),
                out.len(),
                &mut count,
                &mut dropped,
                &mut overflow,
            )
        },
        0
    );
    assert_eq!((count, dropped, overflow), (3, 1, 0));
    assert_eq!((out[0].pc, out[0].key, out[0].wave, out[0].active, out[0].reason), (0x1000_0040, 18, 7, true, 1));
    assert_eq!((out[1].pc, out[1].key, out[1].wave, out[1].active, out[1].reason), (0x1000_0080, 9, 12, false, 4));
    assert_eq!((out[2].pc, out[2].key, out[2].wave, out[2].active, out[2].reason), (0x1000_00c0, 12, 3, true, 8));

    assert_eq!(pc_stream_ffi::rupti_pc_stream_stop(0), 0);
    assert_eq!(pc_stream_ffi::rupti_pc_stream_close(0), 0);

    let d = DRIVER.take();
    assert!(d.calls.contains(&0xb0cc010c), "missing RELEASE_PC_SAMPLER");
    assert_eq!(
        d.writes.iter().rev().find(|&&(off, _)| off == 0x4243dc),
        Some(&(0x4243dc, 0)),
        "Hopper GR PC disarm must write 0 to 0x4243dc"
    );
    assert_eq!(d.closed.len(), d.opened.len());
}

#[test]
fn pc_stream_blackwell_gb202_end_to_end() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    // 9-byte Blackwell samples split across two 32-byte packets for the same TPC!
    let s1 = encode_blackwell_sample(0x2000_0100, 17, 0x2a, true); // reason 1 (selected)
    let s2 = encode_blackwell_sample(0x2000_0200, 8, 0x15, false); // reason 4 (long_scoreboard)
    let mut combined = [0u8; 18];
    combined[..9].copy_from_slice(&s1);
    combined[9..18].copy_from_slice(&s2);
    // Split 13 bytes in packet 1 (complete s1 + 4 bytes of s2), 5 bytes in packet 2 (rest of s2).
    let pkt1 = pack_pc_packet(2, false, &combined[..13]);
    let pkt2 = pack_pc_packet(2, false, &combined[13..18]);

    DRIVER.replace(Driver {
        card_info: true,
        arch: 0x1b0,
        impl_id: 0x2,
        mode: 1,
        gpc_mask: 0x0f,
        tpc_mask: 0xff,
        dma_packets: vec![pkt1, pkt2],
        ..Default::default()
    });

    assert_eq!(pc_stream_ffi::rupti_pc_stream_open(0, 8 << 20), 0);
    assert_eq!(pc_stream_ffi::rupti_pc_stream_start(0), 0);
    DRIVER.with_borrow_mut(|d| d.dma_avail = 64);

    let mut out = [pc::Sample::default(); 8];
    let mut count = 0usize;
    let mut dropped = 0u64;
    let mut overflow = -1i32;
    assert_eq!(
        unsafe {
            pc_stream_ffi::rupti_pc_stream_drain(
                0,
                out.as_mut_ptr(),
                out.len(),
                &mut count,
                &mut dropped,
                &mut overflow,
            )
        },
        0
    );
    assert_eq!((count, dropped, overflow), (2, 0, 0));
    assert_eq!((out[0].pc, out[0].key, out[0].wave, out[0].active, out[0].reason), (0x2000_0100, 17, 0x2a, true, 1));
    assert_eq!((out[1].pc, out[1].key, out[1].wave, out[1].active, out[1].reason), (0x2000_0200, 8, 0x15, false, 4));

    assert_eq!(pc_stream_ffi::rupti_pc_stream_stop(0), 0);
    assert_eq!(pc_stream_ffi::rupti_pc_stream_close(0), 0);
    let d = DRIVER.take();
    assert_eq!(d.writes.iter().rev().find(|&&(off, _)| off == 0x4243dc), Some(&(0x4243dc, 0)));
    assert_eq!(d.closed.len(), d.opened.len());
}

#[test]
fn pc_stream_blackwell_gb100_end_to_end() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    let s1 = encode_blackwell_sample(0x3000_0400, 11, 0x33, true); // reason 8 (math_pipe)
    let pkt1 = pack_pc_packet(1, false, &s1);

    DRIVER.replace(Driver {
        card_info: true,
        arch: 0x1a0,
        impl_id: 0x3,
        mode: 1,
        gpc_mask: 0x03,
        tpc_mask: 0x0f,
        dma_packets: vec![pkt1],
        ..Default::default()
    });

    assert_eq!(pc_stream_ffi::rupti_pc_stream_open(0, 0), 0);
    assert_eq!(pc_stream_ffi::rupti_pc_stream_start(0), 0);
    DRIVER.with_borrow_mut(|d| {
        assert!(d.writes.contains(&(0x4243dc, 0x0f)), "GB100 GR PC enable must write 0x0f");
        d.dma_avail = 32;
    });

    let mut out = [pc::Sample::default(); 4];
    let mut count = 0usize;
    let mut dropped = 0u64;
    let mut overflow = -1i32;
    assert_eq!(
        unsafe {
            pc_stream_ffi::rupti_pc_stream_drain(
                0,
                out.as_mut_ptr(),
                out.len(),
                &mut count,
                &mut dropped,
                &mut overflow,
            )
        },
        0
    );
    assert_eq!((count, dropped, overflow), (1, 0, 0));
    assert_eq!((out[0].pc, out[0].key, out[0].wave, out[0].active, out[0].reason), (0x3000_0400, 11, 0x33, true, 8));

    assert_eq!(pc_stream_ffi::rupti_pc_stream_close(0), 0);
    let d = DRIVER.take();
    assert_eq!(d.writes.iter().rev().find(|&&(off, _)| off == 0x4243dc), Some(&(0x4243dc, 0)));
    assert_eq!(d.closed.len(), d.opened.len());
}

#[test]
fn pc_stream_pagination_overflow_and_errors() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    let mut pkts = Vec::new();
    for p in 0..3u64 {
        let mut buf = [0u8; 24];
        for j in 0..3u64 {
            let s = encode_ampere_sample(0x4000_0000 + (p * 3 + j + 1) * 0x10, 18, j as u8, true);
            buf[(j as usize) * 8..(j as usize + 1) * 8].copy_from_slice(&s);
        }
        pkts.push(pack_pc_packet(p as u32, false, &buf));
    }

    // Invalid & unopened errors before open.
    assert_eq!(pc_stream_ffi::rupti_pc_stream_open(16, 0), -22);
    assert_eq!(pc_stream_ffi::rupti_pc_stream_start(0), -19);
    assert_eq!(pc_stream_ffi::rupti_pc_stream_stop(0), -19);
    assert_eq!(pc_stream_ffi::rupti_pc_stream_close(0), -19);

    DRIVER.replace(Driver {
        card_info: true,
        arch: 0x180,
        impl_id: 0x0,
        mode: 1,
        gpc_mask: 1,
        tpc_mask: 3,
        dma_packets: pkts,
        ..Default::default()
    });

    assert_eq!(pc_stream_ffi::rupti_pc_stream_open(0, 0), 0);
    assert_eq!(pc_stream_ffi::rupti_pc_stream_open(0, 0), -16);
    assert_eq!(pc_stream_ffi::rupti_pc_stream_start(0), 0);
    assert_eq!(pc_stream_ffi::rupti_pc_stream_start(0), -16);

    // Null output pointers rejected with -EINVAL.
    let mut count = 0usize;
    let mut dropped = 0u64;
    let mut overflow = 0i32;
    assert_eq!(
        unsafe {
            pc_stream_ffi::rupti_pc_stream_drain(
                0,
                std::ptr::null_mut(),
                4,
                &mut count,
                &mut dropped,
                &mut overflow,
            )
        },
        -22
    );
    assert_eq!(
        unsafe {
            pc_stream_ffi::rupti_pc_stream_drain(
                0,
                std::ptr::null_mut(),
                0,
                std::ptr::null_mut(),
                &mut dropped,
                &mut overflow,
            )
        },
        -22
    );

    // Paginate with max_out = 4: 3 packets * 3 samples = 9 samples total, zero drops!
    DRIVER.with_borrow_mut(|d| d.dma_avail = 96);
    let mut page1 = [pc::Sample::default(); 4];
    assert_eq!(
        unsafe {
            pc_stream_ffi::rupti_pc_stream_drain(
                0,
                page1.as_mut_ptr(),
                page1.len(),
                &mut count,
                &mut dropped,
                &mut overflow,
            )
        },
        0
    );
    assert_eq!((count, dropped, overflow), (3, 0, 0));
    assert_eq!(page1[0].pc, 0x4000_0010);
    assert_eq!(page1[2].pc, 0x4000_0030);

    let mut page2 = [pc::Sample::default(); 8];
    assert_eq!(
        unsafe {
            pc_stream_ffi::rupti_pc_stream_drain(
                0,
                page2.as_mut_ptr(),
                page2.len(),
                &mut count,
                &mut dropped,
                &mut overflow,
            )
        },
        0
    );
    assert_eq!((count, dropped, overflow), (6, 0, 0));
    assert_eq!(page2[0].pc, 0x4000_0040);
    assert_eq!(page2[5].pc, 0x4000_0090);

    // Overflow notification & recovery.
    DRIVER.with_borrow_mut(|d| {
        d.dma_overflow = true;
        d.dma_avail = 32;
    });
    assert_eq!(
        unsafe {
            pc_stream_ffi::rupti_pc_stream_drain(
                0,
                page2.as_mut_ptr(),
                page2.len(),
                &mut count,
                &mut dropped,
                &mut overflow,
            )
        },
        0
    );
    assert_eq!((count, dropped, overflow), (0, 1, 1));

    // Fork child isolation: child sees -ENODEV on parent's open PC stream.
    extern "C" {
        fn fork() -> i32;
        fn waitpid(pid: i32, status: *mut i32, flags: i32) -> i32;
        fn _exit(code: i32) -> !;
    }
    let child = unsafe { fork() };
    assert!(child >= 0);
    if child == 0 {
        let rc = pc_stream_ffi::rupti_pc_stream_stop(0);
        unsafe { _exit(i32::from(rc != -19)) };
    }
    let mut status = -1;
    assert_eq!(unsafe { waitpid(child, &mut status, 0) }, child);
    assert_eq!(status, 0);

    assert_eq!(pc_stream_ffi::rupti_pc_stream_close(0), 0);
    let d = DRIVER.take();
    assert_eq!(d.closed.len(), d.opened.len());
}

#[test]
fn pc_stream_dma_ring_wraparound_decodes_in_order() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    // Five Hopper packets: the first two live in the tail of the ring
    // (written at buf_size - 64), the rest at the head. A drain that
    // starts at offset 0 must cross the wrap and emit all five in
    // packet order.
    let mut pkts = Vec::new();
    for p in 0..5u64 {
        let s = encode_ampere_sample(0x5000_0000 + (p + 1) * 0x10, 18, 7, true);
        pkts.push(pack_pc_packet(p as u32, false, &s));
    }
    DRIVER.replace(Driver {
        card_info: true,
        arch: 0x180,
        impl_id: 0x0,
        mode: 1,
        gpc_mask: 1,
        tpc_mask: 3,
        dma_packets: pkts,
        packets_before_wrap: 2,
        ..Default::default()
    });
    assert_eq!(pc_stream_ffi::rupti_pc_stream_open(0, 4096), 0);
    // Force `state.get` to the last 64 bytes of the 4096-byte ring:
    // the start backlog ack advances `get` by 4032, leaving the
    // mock's tail packets (written at buf_size - 64) next.
    DRIVER.with_borrow_mut(|d| d.dma_avail = 4032);
    assert_eq!(pc_stream_ffi::rupti_pc_stream_start(0), 0);
    DRIVER.with_borrow_mut(|d| d.dma_avail = 160);
    let mut out = [pc::Sample::default(); 8];
    let mut count = 0usize;
    let mut dropped = 0u64;
    let mut overflow = -1i32;
    assert_eq!(
        unsafe {
            pc_stream_ffi::rupti_pc_stream_drain(
                0,
                out.as_mut_ptr(),
                out.len(),
                &mut count,
                &mut dropped,
                &mut overflow,
            )
        },
        0
    );
    // One drain spans the wrap: 2 tail packets then 3 head packets,
    // in packet order.
    assert_eq!((count, dropped, overflow), (5, 0, 0));
    assert_eq!(out[0].pc, 0x5000_0010);
    assert_eq!(out[1].pc, 0x5000_0020);
    assert_eq!(out[2].pc, 0x5000_0030);
    assert_eq!(out[4].pc, 0x5000_0050);
    assert_eq!(pc_stream_ffi::rupti_pc_stream_close(0), 0);
    let d = DRIVER.take();
    assert_eq!(d.closed.len(), d.opened.len());
}

#[test]
fn pc_stream_open_failure_cleans_up_each_stage() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    let base = || Driver {
        card_info: true,
        arch: 0x180,
        impl_id: 0x0,
        mode: 1,
        gpc_mask: 1,
        tpc_mask: 3,
        ..Default::default()
    };
    // rm_alloc_mem (class 0x3e) failure: client fds are released by
    // open_device's close path and nothing is published.
    DRIVER.replace(Driver {
        fail_class: 0x3e,
        ..base()
    });
    assert_ne!(pc_stream_ffi::rupti_pc_stream_open(0, 4096), 0);
    assert_eq!(pc_stream_ffi::rupti_pc_stream_start(0), -19);
    DRIVER.with_borrow(|d| {
        assert_eq!(d.closed.len(), d.opened.len());
        assert_eq!(d.mapped, 0);
    });
    // pm_start failure: inject an RM status failure on the start step
    // (0xb0cc0105 / 0xb0cc0101 family) via fail_release on the first
    // start control.
    DRIVER.replace(Driver {
        fail_release: 0xb0cc0105,
        ..base()
    });
    assert_ne!(pc_stream_ffi::rupti_pc_stream_open(0, 4096), 0);
    assert_eq!(pc_stream_ffi::rupti_pc_stream_start(0), -19);
    DRIVER.with_borrow(|d| {
        assert_eq!(d.closed.len(), d.opened.len());
        assert_eq!(d.mapped, 0);
        assert_eq!(d.unmapped, 0);
    });
    // rm_map failure: the channel is stopped and fds released.
    DRIVER.replace(Driver {
        map_status: 0x56,
        ..base()
    });
    assert_ne!(pc_stream_ffi::rupti_pc_stream_open(0, 4096), 0);
    assert_eq!(pc_stream_ffi::rupti_pc_stream_start(0), -19);
    DRIVER.with_borrow(|d| {
        assert_eq!(d.closed.len(), d.opened.len());
        assert_eq!(d.mapped, d.unmapped + 1);
    });
}

#[test]
fn pc_stream_overflow_ack_failure_preserves_get() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    let s1 = encode_ampere_sample(0x6000_0010, 18, 7, true);
    let pkt1 = pack_pc_packet(0, false, &s1);
    DRIVER.replace(Driver {
        card_info: true,
        arch: 0x180,
        impl_id: 0x0,
        mode: 1,
        gpc_mask: 1,
        tpc_mask: 3,
        dma_packets: vec![pkt1],
        ..Default::default()
    });
    assert_eq!(pc_stream_ffi::rupti_pc_stream_open(0, 4096), 0);
    assert_eq!(pc_stream_ffi::rupti_pc_stream_start(0), 0);
    DRIVER.with_borrow_mut(|d| {
        d.dma_overflow = true;
        d.dma_avail = 32;
        d.ack_error = -16;
    });
    let mut out = [pc::Sample::default(); 4];
    let mut count = 0usize;
    let mut dropped = 0u64;
    let mut overflow = -1i32;
    // Overflow ack fails: drain returns the ack error, `state.get`
    // must not advance (the mock's failed ack leaves dma_avail
    // untouched, so the same 32 bytes are still next).
    assert_eq!(
        unsafe {
            pc_stream_ffi::rupti_pc_stream_drain(
                0,
                out.as_mut_ptr(),
                out.len(),
                &mut count,
                &mut dropped,
                &mut overflow,
            )
        },
        -16
    );
    // Clear overflow and drain normally: decoding the packet at
    // offset 0 proves `state.get` stayed at 0 despite the failed ack.
    DRIVER.with_borrow_mut(|d| {
        d.dma_overflow = false;
        d.dma_avail = 32;
    });
    assert_eq!(
        unsafe {
            pc_stream_ffi::rupti_pc_stream_drain(
                0,
                out.as_mut_ptr(),
                out.len(),
                &mut count,
                &mut dropped,
                &mut overflow,
            )
        },
        0
    );
    assert_eq!((count, dropped, overflow), (1, 0, 0));
    assert_eq!(out[0].pc, 0x6000_0010);
    assert_eq!(pc_stream_ffi::rupti_pc_stream_close(0), 0);
    let d = DRIVER.take();
    assert_eq!(d.closed.len(), d.opened.len());
}

#[test]
fn pc_stream_normal_drain_ack_failure_preserves_partials() {
    let _guard = AUTO_ORD0_LOCK.lock().unwrap();
    // Blackwell sample split across two packets (13 + 5 bytes): the
    // first drain completes the first packet and leaves a partial
    // sample in the partials table, then the ack fails. The retry
    // must emit both samples exactly once, identically.
    let s1 = encode_blackwell_sample(0x2000_0100, 17, 0x2a, true);
    let s2 = encode_blackwell_sample(0x2000_0200, 8, 0x15, false);
    let mut combined = [0u8; 18];
    combined[..9].copy_from_slice(&s1);
    combined[9..18].copy_from_slice(&s2);
    let pkt1 = pack_pc_packet(2, false, &combined[..13]);
    let pkt2 = pack_pc_packet(2, false, &combined[13..18]);
    DRIVER.replace(Driver {
        card_info: true,
        arch: 0x1b0,
        impl_id: 0x2,
        mode: 1,
        gpc_mask: 0x0f,
        tpc_mask: 0xff,
        dma_packets: vec![pkt1, pkt2],
        ..Default::default()
    });
    assert_eq!(pc_stream_ffi::rupti_pc_stream_open(0, 8 << 20), 0);
    assert_eq!(pc_stream_ffi::rupti_pc_stream_start(0), 0);
    DRIVER.with_borrow_mut(|d| {
        d.dma_avail = 64;
        d.ack_error = -16;
    });
    let mut out = [pc::Sample::default(); 8];
    let mut count = 0usize;
    let mut dropped = 0u64;
    let mut overflow = -1i32;
    let rc = unsafe {
        pc_stream_ffi::rupti_pc_stream_drain(
            0,
            out.as_mut_ptr(),
            out.len(),
            &mut count,
            &mut dropped,
            &mut overflow,
        )
    };
    assert_eq!(rc, -16);
    // Retry with the ack healthy: both samples, in order, no dupes.
    DRIVER.with_borrow_mut(|d| d.dma_avail = 64);
    assert_eq!(
        unsafe {
            pc_stream_ffi::rupti_pc_stream_drain(
                0,
                out.as_mut_ptr(),
                out.len(),
                &mut count,
                &mut dropped,
                &mut overflow,
            )
        },
        0
    );
    assert_eq!((count, dropped, overflow), (2, 0, 0));
    assert_eq!((out[0].pc, out[0].key, out[0].wave, out[0].active, out[0].reason), (0x2000_0100, 17, 0x2a, true, 1));
    assert_eq!((out[1].pc, out[1].key, out[1].wave, out[1].active, out[1].reason), (0x2000_0200, 8, 0x15, false, 4));
    assert_eq!(pc_stream_ffi::rupti_pc_stream_stop(0), 0);
    assert_eq!(pc_stream_ffi::rupti_pc_stream_close(0), 0);
    let d = DRIVER.take();
    assert_eq!(d.closed.len(), d.opened.len());
}
