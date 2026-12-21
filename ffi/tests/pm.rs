#![allow(dead_code)]
#[path = "../src/common.rs"]
#[rustfmt::skip]
mod common;
use common::{__errno_location, SavedErrno};
use rupti_core::ring::Record;

mod rm {
    use rupti_core::rm_proto::{Control, RM_CONTROL};
    use std::cell::RefCell;
    use std::collections::VecDeque;

    pub const IOCTL: usize = 16;
    thread_local! {
        pub static SCRIPT: RefCell<VecDeque<(u32, u32)>> = const { RefCell::new(VecDeque::new()) };
    }
    pub unsafe fn syscall(_: usize, _: usize, request: usize, arg: usize) -> isize {
        assert_eq!(request, RM_CONTROL);
        let frame = &mut *(arg as *mut Control);
        let (cmd, status) = SCRIPT.with_borrow_mut(|s| s.pop_front().unwrap());
        assert_eq!(frame.cmd, cmd);
        if cmd == 0xb0cc011d {
            assert_eq!(frame.size, 3);
            // Only context profiling is permitted when the query succeeds.
            (frame.params as *mut [u8; 3]).write([0, 1, 0]);
        }
        frame.status = status;
        0
    }
}

mod profiler {
    include!("../src/profiler.rs");

    fn run(ctx: u8, script: &[(u32, u32)], expected: i32) {
        crate::rm::SCRIPT.with_borrow_mut(|s| s.extend(script));
        let r = Rm { fd: 3, client: 0, parent: 0, object: 0 };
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
    fn invalid_batch_never_reaches_ioctl() {
        // The empty command script panics on any ioctl, including a valid prefix.
        let rm = Rm { fd: 3, client: 1, parent: 2, object: 3 };
        let profile = ChipProfile { first: 4, read_end: 16, write_end: 12 };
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
