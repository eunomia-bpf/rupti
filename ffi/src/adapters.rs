extern "C" {
    fn hook_launch(
        fnc: unsafe extern "C" fn(
            *mut u8,
            u32,
            u32,
            u32,
            u32,
            u32,
            u32,
            u32,
            *mut u8,
            *mut *mut u8,
            *mut *mut u8,
        ) -> i32,
        f: *mut u8,
        gx: u32,
        gy: u32,
        gz: u32,
        bx: u32,
        by: u32,
        bz: u32,
        sm: u32,
        s: *mut u8,
        p: *mut *mut u8,
        e: *mut *mut u8,
    ) -> i32;
}
#[no_mangle]
pub unsafe extern "C" fn rupti_cuLaunchKernel(
    fnc: unsafe extern "C" fn(
        *mut u8,
        u32,
        u32,
        u32,
        u32,
        u32,
        u32,
        u32,
        *mut u8,
        *mut *mut u8,
        *mut *mut u8,
    ) -> i32,
    f: *mut u8,
    gx: u32,
    gy: u32,
    gz: u32,
    bx: u32,
    by: u32,
    bz: u32,
    sm: u32,
    s: *mut u8,
    p: *mut *mut u8,
    e: *mut *mut u8,
) -> i32 {
    unsafe { hook_launch(fnc, f, gx, gy, gz, bx, by, bz, sm, s, p, e) }
}
extern "C" {
    fn hook_ex(
        fnc: unsafe extern "C" fn(*const u8, *mut u8, *mut *mut u8, *mut *mut u8) -> i32,
        c: *const u8,
        f: *mut u8,
        p: *mut *mut u8,
        e: *mut *mut u8,
    ) -> i32;
}
#[no_mangle]
pub unsafe extern "C" fn rupti_cuLaunchKernelEx(
    fnc: unsafe extern "C" fn(*const u8, *mut u8, *mut *mut u8, *mut *mut u8) -> i32,
    c: *const u8,
    f: *mut u8,
    p: *mut *mut u8,
    e: *mut *mut u8,
) -> i32 {
    unsafe { hook_ex(fnc, c, f, p, e) }
}
extern "C" {
    fn hook_graph(
        fnc: unsafe extern "C" fn(*mut u8, *mut u8) -> i32,
        g: *mut u8,
        s: *mut u8,
    ) -> i32;
}
#[no_mangle]
pub unsafe extern "C" fn rupti_cuGraphLaunch(
    fnc: unsafe extern "C" fn(*mut u8, *mut u8) -> i32,
    g: *mut u8,
    s: *mut u8,
) -> i32 {
    unsafe { hook_graph(fnc, g, s) }
}
extern "C" {
    fn hook_copy(
        fnc: unsafe extern "C" fn(u64, u64, usize, *mut u8) -> i32,
        d: u64,
        s: u64,
        n: usize,
        st: *mut u8,
    ) -> i32;
}
#[no_mangle]
pub unsafe extern "C" fn rupti_cuMemcpyAsync(
    fnc: unsafe extern "C" fn(u64, u64, usize, *mut u8) -> i32,
    d: u64,
    s: u64,
    n: usize,
    st: *mut u8,
) -> i32 {
    unsafe { hook_copy(fnc, d, s, n, st) }
}
extern "C" {
    fn hook_htod(
        fnc: unsafe extern "C" fn(u64, *const u8, usize, *mut u8) -> i32,
        d: u64,
        s: *const u8,
        n: usize,
        st: *mut u8,
    ) -> i32;
}
#[no_mangle]
pub unsafe extern "C" fn rupti_cuMemcpyHtoDAsync(
    fnc: unsafe extern "C" fn(u64, *const u8, usize, *mut u8) -> i32,
    d: u64,
    s: *const u8,
    n: usize,
    st: *mut u8,
) -> i32 {
    unsafe { hook_htod(fnc, d, s, n, st) }
}
extern "C" {
    fn hook_dtoh(
        fnc: unsafe extern "C" fn(*mut u8, u64, usize, *mut u8) -> i32,
        d: *mut u8,
        s: u64,
        n: usize,
        st: *mut u8,
    ) -> i32;
}
#[no_mangle]
pub unsafe extern "C" fn rupti_cuMemcpyDtoHAsync(
    fnc: unsafe extern "C" fn(*mut u8, u64, usize, *mut u8) -> i32,
    d: *mut u8,
    s: u64,
    n: usize,
    st: *mut u8,
) -> i32 {
    unsafe { hook_dtoh(fnc, d, s, n, st) }
}
extern "C" {
    fn hook_alloc(fnc: unsafe extern "C" fn(*mut u64, usize) -> i32, p: *mut u64, n: usize) -> i32;
}
#[no_mangle]
pub unsafe extern "C" fn rupti_cuMemAlloc(
    fnc: unsafe extern "C" fn(*mut u64, usize) -> i32,
    p: *mut u64,
    n: usize,
) -> i32 {
    unsafe { hook_alloc(fnc, p, n) }
}
extern "C" {
    fn hook_alloc_async(
        fnc: unsafe extern "C" fn(*mut u64, usize, *mut u8) -> i32,
        p: *mut u64,
        n: usize,
        s: *mut u8,
    ) -> i32;
}
#[no_mangle]
pub unsafe extern "C" fn rupti_cuMemAllocAsync(
    fnc: unsafe extern "C" fn(*mut u64, usize, *mut u8) -> i32,
    p: *mut u64,
    n: usize,
    s: *mut u8,
) -> i32 {
    unsafe { hook_alloc_async(fnc, p, n, s) }
}
extern "C" {
    fn hook_free(fnc: unsafe extern "C" fn(u64) -> i32, p: u64) -> i32;
}
#[no_mangle]
pub unsafe extern "C" fn rupti_cuMemFree(fnc: unsafe extern "C" fn(u64) -> i32, p: u64) -> i32 {
    unsafe { hook_free(fnc, p) }
}
extern "C" {
    fn hook_free_async(fnc: unsafe extern "C" fn(u64, *mut u8) -> i32, p: u64, s: *mut u8) -> i32;
}
#[no_mangle]
pub unsafe extern "C" fn rupti_cuMemFreeAsync(
    fnc: unsafe extern "C" fn(u64, *mut u8) -> i32,
    p: u64,
    s: *mut u8,
) -> i32 {
    unsafe { hook_free_async(fnc, p, s) }
}
extern "C" {
    fn hook_sync(fnc: unsafe extern "C" fn(*mut u8) -> i32, s: *mut u8) -> i32;
}
#[no_mangle]
pub unsafe extern "C" fn rupti_cuStreamSynchronize(
    fnc: unsafe extern "C" fn(*mut u8) -> i32,
    s: *mut u8,
) -> i32 {
    unsafe { hook_sync(fnc, s) }
}
extern "C" {
    fn hook_ctx(fnc: unsafe extern "C" fn() -> i32) -> i32;
}
#[no_mangle]
pub unsafe extern "C" fn rupti_cuCtxSynchronize(fnc: unsafe extern "C" fn() -> i32) -> i32 {
    unsafe { hook_ctx(fnc) }
}
extern "C" {
    fn hook_function(
        fnc: unsafe extern "C" fn(*mut *mut u8, *mut u8, *const u8) -> i32,
        f: *mut *mut u8,
        m: *mut u8,
        n: *const u8,
    ) -> i32;
}
#[no_mangle]
pub unsafe extern "C" fn rupti_cuModuleGetFunction(
    fnc: unsafe extern "C" fn(*mut *mut u8, *mut u8, *const u8) -> i32,
    f: *mut *mut u8,
    m: *mut u8,
    n: *const u8,
) -> i32 {
    unsafe { hook_function(fnc, f, m, n) }
}
