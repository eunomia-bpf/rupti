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
    rupti_observe(Record { kind, time: unsafe { hook_now() }, object, stream, a, b, c, d });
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

#[repr(C)]
pub struct Launch {
    grid: Dim,
    block: Dim,
    shared: u32,
    stream: Handle,
    attrs: Handle,
    count: u32,
}
adapter!(rupti_cuLaunchKernel(f:Handle,gx:u32,gy:u32,gz:u32,bx:u32,by:u32,bz:u32,m:u32,s:Handle,args:*mut Handle,extra:*mut Handle) 1, f, s, dimensions(Dim(gx,gy,gz),Dim(bx,by,bz),m as usize));
adapter!(rupti_cuLaunchKernelEx(cfg:*const Launch,f:Handle,args:*mut Handle,extra:*mut Handle) 1, f, cfg.as_ref().map_or(0,|v|v.stream as u64), cfg.as_ref().map_or([0;4],|v|dimensions(v.grid,v.block,v.shared as usize)));
adapter!(rupti_cuGraphLaunch(g:Handle,s:Handle) 7, g, s, [0;4]);
adapter!(rupti_cuMemcpyAsync(d:u64,src:u64,n:usize,s:Handle) 2, d, s, [n as u64,src,0,0]);
adapter!(rupti_cuMemcpyHtoDAsync(d:u64,src:Source,n:usize,s:Handle) 2, d, s, [n as u64,src as u64,1,0]);
adapter!(rupti_cuMemcpyDtoHAsync(d:Handle,src:u64,n:usize,s:Handle) 2, d, s, [n as u64,src,2,0]);
adapter!(rupti_cuMemAlloc(p:*mut u64,n:usize) 3, p.as_ref().copied().unwrap_or(0), 0, [n as u64,0,0,0]);
adapter!(rupti_cuMemAllocAsync(p:*mut u64,n:usize,s:Handle) 3, p.as_ref().copied().unwrap_or(0), s, [n as u64,0,0,0]);
adapter!(rupti_cuMemFree(p:u64) 4, p, 0, [0;4]);
adapter!(rupti_cuMemFreeAsync(p:u64,s:Handle) 4, p, s, [0;4]);
adapter!(rupti_cuStreamSynchronize(s:Handle) 5, 0, s, [0;4]);
adapter!(rupti_cuCtxSynchronize() 5, 0, 0, [0;4]);
unsafe fn hash(name: Source) -> u64 {
    let mut h = 14695981039346656037u64;
    if !name.is_null() {
        for i in 0..128 {
            let b = *name.add(i);
            if b == 0 {
                break;
            }
            h = (h ^ b as u64).wrapping_mul(1099511628211);
        }
    }
    h
}
adapter!(rupti_cuModuleGetFunction(p:*mut Handle,m:Handle,n:Source) 6, p.as_ref().copied().unwrap_or(core::ptr::null_mut()), m, [hash(n),0,0,0]);
adapter!(rupti_cuGraphAddKernelNode(out:*mut Handle,g:Handle,deps:*const Handle,n:usize,p:Source) 10, out.as_ref().copied().unwrap_or(core::ptr::null_mut()), g, [n as u64,0,0,0]);
