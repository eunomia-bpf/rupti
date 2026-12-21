pub(super) fn valid<T>(p: *const T, n: usize) -> bool {
    let bytes = n.saturating_mul(core::mem::size_of::<T>());
    !p.is_null() && p.is_aligned() && bytes != 0 && bytes <= isize::MAX as usize && (p as usize).checked_add(bytes).is_some()
}
#[macro_export]
macro_rules! exports {
    ($($name:ident ($($arg:tt)*) $(-> $ty:ty)? $body:block)*) => {
        $(#[no_mangle] unsafe extern "C" fn $name($($arg)*) $(-> $ty)? $body)*
    }
}
#[cfg(not(test))]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    extern "C" { fn rupti_unreachable_panic() -> !; }
    unsafe { rupti_unreachable_panic() }
}
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Callbacks { pub(super) now: extern "C" fn() -> u64, pub(super) create: extern "C" fn(*mut u64) -> i32,
    pub(super) destroy: extern "C" fn(u64) -> i32, pub(super) record: extern "C" fn(u64, u64) -> i32,
    pub(super) query: extern "C" fn(u64) -> i32, pub(super) elapsed: extern "C" fn(*mut f32, u64, u64) -> i32 }
extern "C" { pub(super) fn __errno_location() -> *mut i32; }
pub(super) struct SavedErrno(i32);
impl SavedErrno { pub(super) fn new() -> Self { Self(unsafe { *__errno_location() }) } }
impl Drop for SavedErrno { fn drop(&mut self) { unsafe { *__errno_location() = self.0 } } }
