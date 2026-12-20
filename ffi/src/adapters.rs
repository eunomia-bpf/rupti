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

use super::{rupti_begin_launch, rupti_end, rupti_observe, Record};
type Handle = *mut u8;
type Source = *const u8;
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Dim(pub u32, pub u32, pub u32);
#[repr(C)]
pub struct Config {
    grid: Dim,
    block: Dim,
    shared: usize,
    stream: Handle,
    attrs: Handle,
    count: u32,
}
extern "C" {
    fn hook_enter() -> i32;
    fn hook_leave();
    fn hook_now() -> u64;
}
fn emit(kind: u64, object: u64, stream: u64, [a, b, c, d]: [u64; 4]) {
    rupti_observe(Record {
        kind,
        time: unsafe { hook_now() },
        object,
        stream,
        a,
        b,
        c,
        d,
    });
}
fn dimensions(g: Dim, b: Dim, m: usize) -> [u64; 4] {
    let pair = |x: u32, y: u32| (x as u64) << 32 | y as u64;
    [pair(g.0, g.1), pair(g.2, b.0), pair(b.1, b.2), m as u64]
}

// Capture inputs before forwarding, read output handles only on success.
macro_rules! adapter {
    ($name:ident ($($arg:ident : $ty:ty),*) $kind:literal, $object:expr, $stream:expr, $fields:expr) => {
        #[no_mangle]
        pub unsafe extern "C" fn $name(original:unsafe extern "C" fn($($ty),*)->i32, $($arg:$ty),*)->i32 {
            if hook_enter()==0 { return original($($arg),*); }
            let stream=$stream as u64;
            let start=hook_now();
            let id=if $kind==1 || $kind==2 || $kind==7 {
                rupti_begin_launch(stream,$object as u64,start)
            } else {0};
            let rc=original($($arg),*);
            if id!=0 {rupti_end(id);}
            if $kind==5 {
                emit(5,$object as u64,stream,[hook_now().wrapping_sub(start),1,rc as u64,0]);
            } else if rc==0 {
                emit($kind,$object as u64,stream,$fields);
                if $kind==1 {
                    emit(5,$object as u64,stream,[hook_now().wrapping_sub(start),0,0,0]);
                }
            }
            hook_leave();
            rc
        }
    }
}
adapter!(rupti_cudaLaunchKernel(f:Source,g:Dim,b:Dim,args:*mut Handle,m:usize,s:Handle) 1, f, s, dimensions(g,b,m));
adapter!(rupti_cudaLaunchCooperativeKernel(f:Source,g:Dim,b:Dim,args:*mut Handle,m:usize,s:Handle) 1, f, s, dimensions(g,b,m));
adapter!(rupti_cudaLaunchKernelExC(cfg:*const Config,f:Source,args:*mut Handle) 1, f, cfg.as_ref().map_or(0,|v|v.stream as u64), cfg.as_ref().map_or([0;4],|v|dimensions(v.grid,v.block,v.shared)));
adapter!(rupti_cuLaunchCooperativeKernel(f:Handle,gx:u32,gy:u32,gz:u32,bx:u32,by:u32,bz:u32,m:u32,s:Handle,args:*mut Handle) 1, f, s, dimensions(Dim(gx,gy,gz),Dim(bx,by,bz),m as usize));
adapter!(rupti_cudaGraphLaunch(g:Handle,s:Handle) 7, g, s, [0;4]);
adapter!(rupti_cuMemcpy(d:u64,src:u64,n:usize) 2, d, 0, [n as u64,src as u64,0,0]);
adapter!(rupti_cuMemcpyHtoD(d:u64,src:Source,n:usize) 2, d, 0, [n as u64,src as u64,1,0]);
adapter!(rupti_cuMemcpyDtoH(d:Handle,src:u64,n:usize) 2, d, 0, [n as u64,src as u64,2,0]);
adapter!(rupti_cuMemcpyDtoD(d:u64,src:u64,n:usize) 2, d, 0, [n as u64,src as u64,3,0]);
adapter!(rupti_cuMemcpy2D(desc:Source) 2, desc, 0, [0,0,0,2]);
adapter!(rupti_cuMemcpy3D(desc:Source) 2, desc, 0, [0,0,0,3]);
adapter!(rupti_cuMemcpyDtoDAsync(d:u64,src:u64,n:usize,s:Handle) 2, d, s, [n as u64,src as u64,3,0]);
adapter!(rupti_cuMemcpy2DAsync(desc:Source,s:Handle) 2, desc, s, [0,0,0,2]);
adapter!(rupti_cuMemcpy3DAsync(desc:Source,s:Handle) 2, desc, s, [0,0,0,3]);
adapter!(rupti_cuMemAllocManaged(p:*mut u64,n:usize,flags:u32) 3, p.as_ref().copied().unwrap_or(0), 0, [n as u64,0,0,0]);
adapter!(rupti_cuMemAllocFromPoolAsync(p:*mut u64,n:usize,pool:Handle,s:Handle) 3, p.as_ref().copied().unwrap_or(0), s, [n as u64,0,0,0]);
adapter!(rupti_cuMemAllocPitch(p:*mut u64,pitch:*mut usize,w:usize,h:usize,element:u32) 3, p.as_ref().copied().unwrap_or(0), 0, [pitch.as_ref().copied().unwrap_or(0).saturating_mul(h) as u64,0,0,0]);
adapter!(rupti_cuEventSynchronize(e:Handle) 5, e, 0, [0;4]);
adapter!(rupti_cuStreamWaitEvent(s:Handle,e:Handle,flags:u32) 5, e, s, [0;4]);
adapter!(rupti_cudaMalloc(p:*mut Handle,n:usize) 3, p.as_ref().copied().unwrap_or(core::ptr::null_mut()), 0, [n as u64,0,0,0]);
adapter!(rupti_cudaFree(p:Handle) 4, p, 0, [0;4]);
adapter!(rupti_cudaMemcpy(d:Handle,src:Source,n:usize,k:i32) 2, d, 0, [n as u64,src as u64,k as u64,0]);
adapter!(rupti_cudaMemcpy2D(d:Handle,dp:usize,src:Source,sp:usize,w:usize,h:usize,k:i32) 2, d, 0, [w.saturating_mul(h) as u64,src as u64,k as u64,0]);
adapter!(rupti_cudaMemcpy3D(desc:Source) 2, desc, 0, [0,0,0,3]);
adapter!(rupti_cudaMallocAsync(p:*mut Handle,n:usize,s:Handle) 3, p.as_ref().copied().unwrap_or(core::ptr::null_mut()), s, [n as u64,0,0,0]);
adapter!(rupti_cudaFreeAsync(p:Handle,s:Handle) 4, p, s, [0;4]);
adapter!(rupti_cudaMemcpyAsync(d:Handle,src:Source,n:usize,k:i32,s:Handle) 2, d, s, [n as u64,src as u64,k as u64,0]);
adapter!(rupti_cudaMemcpy2DAsync(d:Handle,dp:usize,src:Source,sp:usize,w:usize,h:usize,k:i32,s:Handle) 2, d, s, [w.saturating_mul(h) as u64,src as u64,k as u64,0]);
adapter!(rupti_cudaMemcpy3DAsync(desc:Source,s:Handle) 2, desc, s, [0,0,0,3]);
adapter!(rupti_cudaMallocManaged(p:*mut Handle,n:usize,flags:u32) 3, p.as_ref().copied().unwrap_or(core::ptr::null_mut()), 0, [n as u64,0,0,0]);
adapter!(rupti_cudaMallocFromPoolAsync(p:*mut Handle,n:usize,pool:Handle,s:Handle) 3, p.as_ref().copied().unwrap_or(core::ptr::null_mut()), s, [n as u64,0,0,0]);
adapter!(rupti_cudaMallocPitch(p:*mut Handle,pitch:*mut usize,w:usize,h:usize) 3, p.as_ref().copied().unwrap_or(core::ptr::null_mut()), 0, [pitch.as_ref().copied().unwrap_or(0).saturating_mul(h) as u64,0,0,0]);
adapter!(rupti_cudaEventSynchronize(e:Handle) 5, e, 0, [0;4]);
adapter!(rupti_cudaStreamWaitEvent(s:Handle,e:Handle,flags:u32) 5, e, s, [0;4]);
adapter!(rupti_cudaDeviceSynchronize() 5, 0, 0, [0;4]);
adapter!(rupti_cudaStreamSynchronize(s:Handle) 5, 0, s, [0;4]);
