#![allow(dead_code)]
#[path = "../../src/ffi/common.rs"]
mod common;
use common::{__errno_location, SavedErrno};
use rupti::{
    fecs, pc, pma, profiler_ops, report,
    ring::{self, Record},
    rm_proto,
};

mod rm {
    use rupti::rm_proto::{Control, RM_CONTROL};
    use std::cell::RefCell;
    use std::collections::VecDeque;

    pub const IOCTL: usize = 16;
    thread_local! {
        pub static OPS: RefCell<Vec<rupti::pma::RegOp>> = const { RefCell::new(Vec::new()) };
        pub static PHASES: RefCell<Vec<(u32,u32,u32,u8)>> = const { RefCell::new(Vec::new()) };
        pub static SCRIPT: RefCell<VecDeque<(u32, u32)>> = const { RefCell::new(VecDeque::new()) };
    }
    pub unsafe fn syscall(_: usize, _: usize, request: usize, arg: usize) -> isize {
        assert_eq!(request, RM_CONTROL);
        let frame = &mut *(arg as *mut Control);
        let (cmd, status) = SCRIPT.with_borrow_mut(|s| s.pop_front().unwrap());
        assert_eq!(frame.cmd, cmd);
        if cmd == 0x20801701 {
            assert_eq!(frame.size, 16);
            (frame.params as *mut u32).write(0x190);
        }
        if cmd == 0x20801201 {
            assert_eq!(frame.size, 32);
            let request = &*(frame.params as *const [u64; 4]);
            assert_eq!(request[0], 2);
            let info = &mut *(request[1] as *mut [[u32; 2]; 2]);
            assert_eq!(*info, [[0x17, 0], [0x20, 0]]);
            info[0][1] = 6;
            info[1][1] = 2;
        }
        if cmd == 0x2080122a {
            assert_eq!(frame.size, 24);
            (frame.params as *mut u64).add(2).write(0b1010);
        }
        if cmd == 0x2080122b {
            assert_eq!(frame.size, 24);
            let word = &mut *(frame.params as *mut u64).add(2);
            *word |= match *word {
                1 => 0b101 << 32,
                3 => 0b111 << 32,
                _ => panic!("unexpected GPC"),
            };
        }
        if cmd == 0xb0cc011d {
            assert_eq!(frame.size, 3);
            // Only context profiling is permitted when the query succeeds.
            (frame.params as *mut [u8; 3]).write([0, 1, 0]);
        }
        if cmd == 0xb0cc010a {
            let b = &mut *(frame.params as *mut rupti::rm_proto::Batch);
            OPS.with_borrow_mut(|v| v.extend_from_slice(&b.ops[..b.count as usize]));
            PHASES.with_borrow_mut(|v| v.push((b.mode, b.count, b.ops[0].offset, b.ops[0].kind)));
            if status == 4 {
                b.ops[1].status = 4;
                b.ops[2].status = 0x20;
                frame.status = 0;
                return 0;
            }
            if status > 0xff {
                b.ops[(status >> 8) as usize - 1].status = status as u8;
                frame.status = 0;
                return 0;
            }
            b.passed = 1;
        }
        frame.status = status;
        0
    }
}

mod profiler {
    include!("../../src/ffi/profiler.rs");

    #[test]
    fn sparse_topology() {
        let rm = Rm {
            fd: 3,
            client: 1,
            parent: 2,
            object: 3,
        };
        let mut out = Topology::default();
        let script = [
            (0x20801701, 0),
            (0x20801201, 0),
            (0x2080122a, 0),
            (0x2080122b, 0),
            (0x2080122b, 0),
        ];
        crate::rm::SCRIPT.with_borrow_mut(|s| s.extend(script));
        assert_eq!(unsafe { rupti_rm_topology(&rm, &mut out) }, 0);
        assert_eq!(
            (out.blackwell, out.gpcs, out.sms, out.max_tpc),
            (0, 2, 10, 6)
        );
        assert_eq!(out.counts[..2], [2, 3]);
        assert_eq!(out.masks[..2], [0b101, 0b111]);
        crate::rm::SCRIPT.with_borrow_mut(|s| s.extend([(0x20801701, 7)]));
        assert_eq!(unsafe { rupti_rm_topology(&rm, &mut out) }, 7);
        assert_eq!(out.sms, 10);
    }

    #[test]
    fn physical_topology_and_auto_counters() {
        let rm = Rm {
            fd: 3,
            client: 1,
            parent: 2,
            object: 3,
        };
        let profile = ChipProfile {
            first: 0,
            read_end: 0x2000000,
            write_end: 0x2000000,
        };
        for (architecture, implementation, phases, physical_sm, sm1) in [
            (0x1a0, 0, 19, 0x181400, 0x182800),
            (0x1b0, 0xb, 19, 0x180e00, 0x181a00),
            (0x1b0, 2, 17, 0x201c00, 0x201e00),
        ] {
            let mut top = Topology {
                architecture,
                implementation,
                blackwell: 1,
                gpcs: 1,
                max_tpc: 6,
                sms: 4,
                ..Topology::default()
            };
            top.counts[0] = 2;
            top.masks[0] = 0b100001;
            crate::rm::SCRIPT.with_borrow_mut(|s| {
                s.clear();
                s.extend((0..phases).map(|_| (0xb0cc010a, 0)));
            });
            crate::rm::OPS.take();
            assert_eq!(unsafe { rupti_pc_program_topology(&rm, &profile, &top) }, 0);
            crate::rm::SCRIPT.with_borrow(|s| assert!(s.is_empty()));
            let ops = crate::rm::OPS.take();
            assert!(ops
                .iter()
                .any(|r| r.offset == physical_sm + 0x128 && r.value == 2));
            assert!(ops.iter().any(|r| r.offset == sm1 + 0x128 && r.value == 3));
            assert_eq!((ops[0].offset, ops[0].value, ops[0].kind), (0x4243dc, 0, 1));
            let last = ops.last().unwrap();
            let en = pma::pc_enable_value(pma::variant(architecture, implementation).unwrap());
            assert_eq!((last.offset, last.value, last.kind), (0x4243dc, en, 1));
            crate::rm::SCRIPT.with_borrow_mut(|s| s.push_back((0xb0cc010a, 0)));
            let mut out = [0; 9];
            assert_eq!(
                unsafe { rupti_pm_program(&rm, &profile, &top, &mut out) },
                0
            );
            let expected =
                pma::pmm_counter_profile(pma::variant(architecture, implementation).unwrap());
            assert_eq!(Some(out), expected);
            let ops = crate::rm::OPS.take();
            if matches!(
                pma::variant(architecture, implementation),
                Some(pma::Variant::Gb20b)
            ) {
                assert_eq!(ops.len(), 18);
                assert!(ops.iter().all(|r| (0x180400..0x181200).contains(&r.offset)));
            } else {
                assert_eq!(ops.len(), 36);
            }
            top.masks[0] = 1;
            assert_eq!(
                unsafe { rupti_pc_program_topology(&rm, &profile, &top) },
                -22
            );
            crate::rm::SCRIPT.with_borrow(|s| assert!(s.is_empty()));
        }
    }

    fn run(ctx: u8, script: &[(u32, u32)], expected: i32) {
        crate::rm::SCRIPT.with_borrow_mut(|s| s.extend(script));
        let r = Rm {
            fd: 3,
            client: 0,
            parent: 0,
            object: 0,
        };
        let mut stream: Stream = unsafe { core::mem::zeroed() };
        stream.size = 4096;
        stream.ctx = ctx;
        assert_eq!(unsafe { rupti_pm_start(&r, &mut stream, 0) }, expected);
        crate::rm::SCRIPT.with_borrow(|s| assert!(s.is_empty()));
    }
    #[test]
    fn permission_and_reservation() {
        let mut setup = [
            (0xb0cc011d, 0x56),
            (0xb0cc0301, 0),
            (0xb0cc0105, 0),
            (0xb0cc0101, 0),
            (0xb0cc0103, 0),
            (0xb0cc0107, 0),
        ];
        run(0, &setup, 0);
        setup[0].1 = 0;
        run(1, &setup, 0);
        run(0, &setup[..1], -13);
        run(1, &[(0xb0cc011d, 0x55)], 0x55);
    }
    #[test]
    fn blackwell_phases() {
        let rm = Rm {
            fd: 3,
            client: 1,
            parent: 2,
            object: 3,
        };
        let profile = ChipProfile {
            first: 0,
            read_end: 0x2000000,
            write_end: 0x2000000,
        };
        let mut b: Batch = unsafe { core::mem::zeroed() };
        let program = |b: &mut Batch| unsafe { rupti_pc_program(&rm, &profile, b, 7, 1, 1, &1, 1) };
        for mode in [0, 1] {
            b.mode = mode;
            crate::rm::SCRIPT.with_borrow_mut(|s| {
                s.push_back((0xb0cc010e, 0));
                s.extend([(0xb0cc010a, 0); 5]);
            });
            assert_eq!(program(&mut b), 0);
            assert_eq!(
                crate::rm::PHASES.take(),
                [
                    (mode, 12, 0x2b1128, 0),
                    (mode, 4, 0x200300, 0),
                    (mode, 1, 0x424304, 0),
                    (mode, 18, 0x200928, 0),
                    (mode, 1, 0x4243dc, 1)
                ]
            );
        }
        crate::rm::SCRIPT.with_borrow_mut(|s| s.extend([(0xb0cc010e, 0), (0xb0cc010a, 4)]));
        assert_eq!(program(&mut b), -5);
        assert_eq!(
            (b.count, b.ops[0].status, b.ops[1].status, b.ops[2].status),
            (12, 0, 4, 0x20)
        );
        for (phase, error, expected) in [
            (0, 0x504, 0),
            (0, 0xa04, 0),
            (0, 0x404, -5),
            (0, 0x51b, -5),
            (1, 0x104, 0),
            (1, 0x11b, -5),
            (3, 0x104, -5),
            (4, 0x104, -5),
        ] {
            crate::rm::SCRIPT.with_borrow_mut(|s| {
                s.clear();
                s.push_back((0xb0cc010e, 0));
                s.extend((0..5).map(|i| (0xb0cc010a, if i == phase { error } else { 0 })));
            });
            assert_eq!(program(&mut b), expected);
        }
        b.mode = 2;
        assert_eq!(program(&mut b), -22);
        assert_eq!(unsafe { rupti_pm_exec(&rm, &profile, &mut b) }, -22);
    }
    #[test]
    fn invalid_batch_never_reaches_ioctl() {
        // The empty command script panics on any ioctl, including a valid prefix.
        let rm = Rm {
            fd: 3,
            client: 1,
            parent: 2,
            object: 3,
        };
        let profile = ChipProfile {
            first: 4,
            read_end: 16,
            write_end: 12,
        };
        let mut batch: Batch = unsafe { core::mem::zeroed() };
        assert!(batch.write(4, 1, 1, 0));
        assert!(batch.write(profile.write_end, 1, 1, 0));
        assert_eq!(unsafe { rupti_pm_exec(&rm, &profile, &mut batch) }, -22);
    }
    #[test]
    fn reservation_denial_unwinds() {
        run(
            0,
            &[
                (0xb0cc011d, 0x56),
                (0xb0cc0301, 0),
                (0xb0cc0105, 0),
                (0xb0cc0101, 0x55),
                (0xb0cc0106, 0),
                (0xb0cc0302, 0),
            ],
            0x55,
        );
    }
}
