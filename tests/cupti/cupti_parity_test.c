// The application has no CUDA or CUPTI link dependency. Resolve both locally.
#define _GNU_SOURCE
#include "cupti_test.h"
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdio.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>
#include <sys/wait.h>

#define OK(expr) assert((expr) == 0)
typedef struct { U id, pad; Q value[8]; } Attr;
static Attr attrs[] = {{.id = 2, .value = {1}}, {.id = 4, .value = {2ULL | (3ULL << 32), 4}},
                       {.id = 5, .value = {2}}, {.id = 8, .value = {(U)-3}}};
#define CONFIG {{2,1,1},{8,2,1},128,STREAM,attrs,4}

#if defined(PARITY_DRIVER)
static _Thread_local Handle current = (Handle)8, previous;
static U queries, detached, public_launches, revision;
static int destroyed;
int cuCtxGetCurrent(Handle *out) { *out = current; return 0; }
int cuCtxGetDevice(int *out) { *out = current == (Handle)8 ? 0 : 1; return !current; }
int cuCtxSetCurrent(Handle c) { current = c; return 0; }
int cuCtxCreate_v2(Handle *out, U flags, int dev) {
    assert(!flags && dev == 1);
    destroyed = 0;
    *out = current = (Handle)0x100000009ULL;
    return 0;
}
int cuCtxDestroy_v2(Handle c) { assert(c != current); destroyed = 1; return 0; }
int cuCtxPushCurrent_v2(Handle c) {
    if (destroyed || c != (Handle)0x100000009ULL) return 1;
    previous = current; current = c; return 0;
}
int cuCtxPopCurrent_v2(Handle *out) { *out = current; current = previous; return 0; }
int cuDeviceGetAttribute(int *out, int attr, int dev) {
    static const int cc[][2] = {{9,0},{12,0},{12,1},{6,1},{8,9},{7,5},{10,0}};
    if (dev < 0 || dev >= 7 || (attr != 75 && attr != 76)) return 1;
    *out = cc[dev][attr-75]; return 0;
}
int cuFuncGetAttribute(int *out, int a, Handle f) {
    static const int values[10] = {[1]=4096,[3]=32,[4]=72,[7]=2,[8]=98304,[9]=50};
    if (f == (Handle)88) return 1;
    assert(a >= 0 && a < 10 && values[a]);
    ++queries;
    if (f == (Handle)44) return 1;
    *out = values[a] + (a == 1 ? revision : 0);
    return 0;
}
int cuKernelGetAttribute(int *out, int a, Handle f, int dev) {
    assert(f == (Handle)88 && !dev);
    return cuFuncGetAttribute(out, a, FUNC);
}
int cuFuncGetName(const char **out, Handle f) {
    *out = "driver"; return f == (Handle)88;
}
int cuKernelGetName(const char **out, Handle f) {
    *out = "library"; return f != (Handle)88;
}
int cuModuleGetFunction(Handle *out, Handle module, const char *name) {
    assert(module && name); *out = FUNC; return 0;
}
int cuLibraryGetKernel(Handle *out, Handle library, const char *name) {
    assert(library && name); *out = (Handle)88; return 0;
}
int cuModuleUnload(Handle module) { assert(module); ++revision; return 0; }
int cuLibraryUnload(Handle library) { assert(library); ++revision; return 0; }
int cuLaunchKernelEx(const rupti_launch_config *c, Handle f, Handle *a, Handle *e) {
    assert(c && f && !a && !e); ++public_launches; return 0;
}
int cuMemAlloc_v2(Q *ptr, size_t n) { *ptr = 1234; return n == 0; }
int cuMemFree_v2(Q ptr) { return ptr != 1234; }
int cuCtxSynchronize(void) { return 0; }
int cuEventCreate(Handle *out, U flags) { static uintptr_t next=1000; *out = (Handle)++next; return flags; }
int cuEventRecord(Handle e, Handle s) { (void)s; return !e; }
int cuEventDestroy_v2(Handle e) { return !e; }
static int pending;
void set_pending(int value) { pending=value; }
int cuEventQuery(Handle e) { return pending ? 600 : !e; }
int cuStreamQuery(Handle s) { return pending ? 600 : !s; }
int cuMemcpy(Q dst,Q src,size_t n) { return !dst || !src || !n; }
int cuEventElapsedTime(float *ms, Handle a, Handle b) { *ms = 0.01f; return !a || !b; }
int cuStreamDestroy_v2(Handle s) { return !s; }
int cuMemcpyHtoD_v2(Q dst, const void *src, size_t n) { return !dst || !src || !n; }
int cuMemcpyDtoH_v2(Handle dst, Q src, size_t n) { return !dst || !src || !n; }
int cuMemcpyDtoD_v2(Q dst, Q src, size_t n) { return !dst || !src || !n; }
int cuMemsetD8_v2(Q dst, uint8_t value, size_t n) { return !dst || value != 7 || n != 64; }
int cuMemsetD16_v2(Q dst, uint16_t value, size_t n) { return !dst || value != 7 || n != 32; }
int cuMemsetD32_v2(Q dst, U value, size_t n) { return !dst || value != 7 || n != 16; }
int cuMemAllocAsync(Q *out, size_t n, Handle s) {
    static Q address = 0x10000; *out = (address += 4096); return n != 64 || s != STREAM;
}
int cuMemAllocFromPoolAsync(Q *out, size_t n, Handle pool, Handle s) {
    return !pool || cuMemAllocAsync(out,n,s);
}
int cuMemFreeAsync(Q address, Handle s) { return !address || s != STREAM; }
int cuGraphClone(Handle *out, Handle g) { *out = (Handle)55; return !g; }
int cuGraphGetNodes(Handle g, Handle *nodes, size_t *n) {
    assert(g);
    if (nodes) for (size_t i = 0; i < *n; ++i) nodes[i] = (Handle)(1000+i);
    *n = 257; return 0;
}
int cuGraphNodeFindInClone(Handle *node, Handle src, Handle g) {
    *node = (Handle)((uintptr_t)src+500); return !g;
}
int cuGraphNodeGetType(Handle node, int *type) { *type = 0; return !node; }

typedef void (*Callback)(Handle,U,U,const void *);
static Callback installed;
static uint8_t enabled[25][1024];
static _Alignas(32) uint8_t ring[65536*32];
int cuMemHostAlloc(Handle *out, size_t n, U flags) {
    *out = ring; return n != sizeof ring || flags != 2;
}
int cuMemHostGetDevicePointer_v2(Q *out, Handle p, U flags) {
    *out = (uintptr_t)p; return flags;
}
static int subscribe(U *out, Callback cb, Handle user) {
    assert(!installed && !user); installed = cb; *out = 11; return 0;
}
static int unsubscribe(U h) {
    assert(h == 11 && installed); ++detached; installed = NULL; return 0;
}
static int enable(U on, U h, U dom, U id) {
    assert(h == 11 && dom < 25 && id < 1024); enabled[dom][id] = on; return 0;
}
static int domain(U on, U h, U dom) {
    assert(h == 11); memset(enabled[dom], on, sizeof enabled[dom]); return 0;
}
static int all(U on, U h) { assert(h == 11); memset(enabled,on,sizeof enabled); return 0; }
static int timer(int dev, Q *out) {
    struct timespec ts;
    assert(dev == 0 || dev == 1); OK(clock_gettime(CLOCK_MONOTONIC_RAW, &ts));
    *out = (Q)ts.tv_sec*1000000000+ts.tv_nsec; return 0;
}
static int idle(Handle *pb, Handle ctx) { return !pb || !ctx; }
static int stamp(Handle ctx, U engine, Handle *pb, Q address) {
    assert(ctx && pb && engine <= 6);
    Q *words = (Q *)address;
    timer(0, words+1); words[0] = 1; return 0;
}
static void fire(U domain, U id, const void *packet) {
    if (installed && enabled[domain][id]) installed(NULL,domain,id,packet);
}
void mock_frame(U dom, U id, U exit, const void *params, int result) {
    Q data[15] = {[0]=sizeof data,[5]=(Q)&result,[7]=(Q)params,[8]=(Q)current,[10]=id|((Q)exit<<32)};
    fire(dom,id,data);
}
static void api(U dom, U id, U exit, const void *params) {
    Q data[15] = {[0]=sizeof data,[7]=(Q)params,[8]=(Q)current,[10]=id|((Q)exit<<32)};
    fire(dom,id,data);
}
void mock_kernel(Handle stream) {
    rupti_launch_config c = CONFIG;
    c.stream = stream;
    Handle pb = STREAM, params[] = {&c,FUNC,NULL,NULL};
    Q kernel[] = {0,(Q)current,stream ? (Q)stream : 0x8888,9,(Q)FUNC,2ULL|(1ULL<<32),8ULL|(2ULL<<32),1ULL|(1ULL<<32),1};
    api(6,652,0,params);
    fire(3,1,kernel); kernel[6]=(Q)&pb; fire(3,4,kernel); fire(3,5,kernel);
    api(6,652,1,params);
}
// A library retains this private entry point before CUPTI is present.
static void private_launch(void) {
    if (installed) {
        // The device-reset callback has only an int. Keep the next byte
        // inaccessible so a speculative pointer-sized decode is observable.
        size_t page = sysconf(_SC_PAGESIZE);
        char *area = mmap(NULL, 2*page, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
        assert(area != MAP_FAILED);
        OK(mprotect(area+page,page,PROT_NONE));
        int *dev = (int *)(area+page-sizeof(int));
        *dev = 1;
        assert(enabled[6][545]);
        api(6,545,0,dev);
        api(6,545,1,dev);
        OK(munmap(area,2*page));
    }
    mock_kernel(STREAM);
    Q address=0x12345, alloc[]={(Q)&address,64,(Q)STREAM}, release[]={address,(Q)STREAM}, copy[]={1,2,64,1};
    api(7,373,0,alloc); api(6,598,0,alloc); api(6,598,1,alloc); api(7,373,1,alloc);
    api(7,375,0,release); api(7,375,1,release);
    api(7,31,0,copy); api(7,31,1,copy);
}
int cuGetExportTable(const void **out, const uint8_t *uuid) {
    static Handle tc[] = {(Handle)80,[3]=subscribe,unsubscribe,[6]=enable,domain,all,NULL};
    static Handle pb[] = {(Handle)240,[5]=idle,[29]=stamp};
    static Handle pt[] = {(Handle)56,[6]=timer};
    static Handle lt[] = {(Handle)16,private_launch};
    switch (uuid[0]) {
    case 0x2c: *out=tc; break;
    case 0xa6: *out=pb; break;
    case 0xb1: *out=pt; break;
    case 0xcc: *out=lt; break;
    default: return 1;
    }
    return 0;
}
U stats(U i) { return i == 0 ? queries : i == 1 ? detached : public_launches; }
#elif defined(PARITY_RUNTIME)
int cudaFuncGetName(const char **out, Handle f) { *out="runtime"; return f!=FUNC; }
int cudaGetFuncBySymbol(Handle *out, Handle f) { *out=f; return 0; }
int cudaLaunchKernelExC(const rupti_runtime_config *c, Handle f, Handle *a) {
    return !c || !f || a || attrs[1].id!=4;
}
int cudaMemcpy(Handle dst, const void *src, size_t n, U dir) {
    return !dst || !src || n!=64 || dir!=1;
}
int cudaMemset(Handle dst, int v, size_t n) { return !dst || v!=7 || n!=64; }
int cudaMallocAsync(Handle *out, size_t n, Handle s) { *out=FUNC; return n!=64 || s!=STREAM; }
int cudaMallocFromPoolAsync(Handle *out, size_t n, Handle pool, Handle s) {
    return !pool || cudaMallocAsync(out,n,s);
}
int cudaFreeAsync(Handle address, Handle s) { return !address || s!=STREAM; }
#else
static Handle lib, driver, sub;
static U (*stats)(U);
static __typeof__(&cuptiActivityGetNextRecord) next_record;
static __typeof__(&cuptiActivityFlushAll) flush;
static __typeof__(&cuptiUnsubscribe) unsubscribe;
static __typeof__(&nvtxMarkA) mark;
static atomic_uint counts[64], notices[32], callbacks, busy, release, returned, hold, marker_starts, marker_ends;
static U stream_id, expected_shared, kernel_index;
static bool private_mode, reload, unavailable, kernel11;
static const char *first_marker;
static Handle symbol(const char *name) {
    Handle fn=dlsym(lib,name); assert(fn); return fn;
}
#define API(name) ((__typeof__(&name))symbol(#name))
#define FN(name, ...) ((int (*)(__VA_ARGS__))symbol(#name))
static U word(const void *p, size_t off) {
    U n; memcpy(&n,(const char *)p+off,sizeof n); return n;
}
static Q wide(const void *p, size_t off) {
    Q n; memcpy(&n,(const char *)p+off,sizeof n); return n;
}
static void pause_reader(void) {
    atomic_store(&busy,1);
    while (!atomic_load(&release)) sched_yield();
}
static size_t max_records;
static bool deny_request;
static void request(uint8_t **p, size_t *capacity, size_t *max) {
    if (hold == 1) pause_reader();
    if (deny_request) { *p=NULL; *capacity=*max=0; return; }
    *capacity=65536; *max=max_records; *p=malloc(*capacity); assert(*p);
}
static void launch_fields(void *p, bool enabled) {
    if (kernel11) assert((int)word(p,216)==(enabled ? -3 : 0));
    Q queued = wide(p,120), submitted = wide(p,128);
    if (enabled) assert(queued && queued <= submitted);
    else assert(!queued && !submitted);
    assert((word(p,136)&255) == enabled);
    assert(word(p,176)==2u*enabled && word(p,180)==3u*enabled && word(p,184)==4u*enabled);
    assert(word(p,188)==2u*enabled && !wide(p,144));
}
static void check_kernel(void *p) {
    if (unavailable) {
        assert(!word(p,4) && !word(p,76) && word(p,80)==128 && !word(p,84));
        assert(!word(p,88) && word(p,140)==128 && !wide(p,192));
        assert(!word(p,176) && !word(p,180) && !word(p,184));
        return;
    }
    assert(word(p,4)==(72u<<16 | 0u<<8 | 0x22u));
    assert(word(p,80)==128 && word(p,84)==32 && word(p,88)==1024 && wide(p,192)==1024);
    assert(((word(p,136)>>8)&0xff)==1 && ((word(p,136)>>16)&0xff)==50);
    assert(word(p,140)==135168 && word(p,172)==1);
    launch_fields(p, !private_mode || kernel_index != 0);
    const char *name=(const char *)wide(p,104);
    if (reload) {
        char expected[48];
        snprintf(expected,sizeof expected,"jit-%u",kernel_index);
        assert(!strcmp(name,expected));
        assert(word(p,76)==4097+kernel_index++);
    } else {
        assert(word(p,76)==expected_shared);
        assert(!strcmp(name,private_mode || kernel_index<2 ? "driver":"runtime"));
        ++kernel_index;
    }
}
static void done(Handle ctx,U stream,uint8_t *buf,size_t cap,size_t used) {
    assert(!ctx && !stream && used<=cap);
    if (hold==1) assert(cap==65536 && used<=112);
    void *p=NULL;
    int rc;
    while (!(rc=next_record(buf,used,&p))) {
        U k=word(p,0);
        assert(k<64);
        if (k==10) check_kernel(p);
        else if (k==12) {
            U flags=word(p,4);
            const char *name=(const char *)wide(p,40);
            if (flags==2) ++marker_starts;
            else if (flags==4) ++marker_ends;
            if (flags!=4) {
                assert(name && strcmp(name,"<marker>"));
                if (!strcmp(name,"repeat")) {
                    if (!first_marker) first_marker=name;
                    assert(name==first_marker);
                }
            }
        } else if (k==1) {
            assert(wide(p,8)==64 && !(word(p,4)>>24));
        } else if (k==2) {
            assert(wide(p,8)==64 && word(p,4)==7 && word(p,48)==0x30000);
        } else if (k==49) {
            assert(wide(p,24)==64 && word(p,60)==stream_id && word(p,72)==1);
        } else if (k==45) {
            assert(wide(p,16)==64 && wide(p,24) && wide(p,32)>=wide(p,24));
        } else if (k==38) assert(private_mode && word(p,4)==4);
        else assert(0);
        ++counts[k];
    }
    assert(rc==12);
    free(buf);
}
static void callback(Handle data,U d,U id,const Info *info) {
    assert(data==&sub && info);
    if (d==3) { assert(id<32); ++notices[id]; }
    else {
        if (hold==2) pause_reader();
        ++callbacks;
    }
}
static void no_drops(void) {
    size_t n=1;
    OK(flush(1));
    OK(API(cuptiActivityGetNumDroppedRecords)(NULL,0,&n));
    if (n) fprintf(stderr, "drops %zu kernels %u markers %u allocs %u\n",n,counts[10],counts[12],counts[49]);
    assert(!n);
}
static void attach(void) {
    OK(API(cuptiSubscribe)(&sub,callback,&sub));
    OK(API(cuptiActivityRegisterCallbacks)(request,done));
    OK(API(cuptiGetStreamId)(NULL,STREAM,&stream_id));
    U dev=9;
    OK(API(cuptiGetDeviceId)((Handle)8,&dev)); assert(dev==0);
}
static void private_test(void (*launch)(void)) {
    U initial_detaches=stats(1);
    for (U i=0;i<2;++i) {
        attach();
        OK(API(cuptiEnableCallback)(1,sub,1,652));
        OK(API(cuptiActivityEnableLaunchAttributes)(i));
        OK(API(cuptiActivityEnableLatencyTimestamps)(i));
        OK(API(cuptiActivityEnableAllSyncRecords)(i));
        U kinds[]={10,1,45,49,38};
        for (U j=0;j<5;++j) OK(API(cuptiActivityEnable)(kinds[j]));
        launch();
        no_drops();
        assert(counts[38]==i);
        assert(counts[10]==i+1 && callbacks==2*(i+1) && !stats(2));
        assert(counts[1]==i+1 && counts[45]==i+1 && counts[49]==2*(i+1));
        // Unsubscribe alone must remove the private dispatch hook, even
        // when a collection kind was left enabled. Reattach without finalize.
        if (!i) OK(unsubscribe(sub));
        else OK(API(cuptiFinalize)());
        assert(stats(1)==initial_detaches+i+1);
        launch();
        if (i) assert(flush(1)==7);
        else no_drops();
        assert(counts[38]==i);
        assert(counts[10]==i+1 && callbacks==2*(i+1));
    }
}
static void contexts_test(void) {
    Handle second;
    U a,b,c,dev;
    OK(API(cuptiGetDeviceId)((Handle)0x100000009ULL,&dev)); assert(dev==1);
    OK(API(cuptiGetDeviceId)(NULL,&dev)); assert(dev==0);
    OK(FN(cuCtxCreate_v2,Handle *,U,int)(&second,0,1));
    OK(API(cuptiGetDeviceId)((Handle)8,&dev)); assert(!dev);
    OK(FN(cuCtxSetCurrent,Handle)((Handle)8));
    OK(API(cuptiGetDeviceId)(second,&dev)); assert(dev==1);
    OK(API(cuptiGetContextId)((Handle)8,&a));
    OK(API(cuptiGetContextId)(second,&b)); assert(b>a);
    OK(FN(cuCtxDestroy_v2,Handle)(second));
    assert(API(cuptiGetDeviceId)(second,&dev)==3);
    OK(API(cuptiGetContextId)(second,&c)); assert(c>b);
    OK(API(cuptiGetStreamId)(NULL,NULL,&a)); assert(!a);
    OK(API(cuptiGetStreamIdEx)(NULL,NULL,1,&a));
    OK(API(cuptiGetStreamId)(NULL,(Handle)2,&b)); assert(a && a==b);
    OK(FN(cuStreamDestroy_v2,Handle)(STREAM));
    OK(API(cuptiGetStreamId)(NULL,STREAM,&a)); assert(a>stream_id);
    stream_id=a;
    const char *expected[]={"GH100","GB202","GB10","GP102","AD102","TU102","GB100"};
    for (U i=0;i<7;++i) {
        struct { size_t size; Handle reserved; size_t index; const char *name; } chip =
            {sizeof chip,NULL,i,NULL};
        OK(API(cuptiDeviceGetChipName)(&chip)); assert(!strcmp(chip.name,expected[i]));
    }
}
static void kernels_test(void) {
    OK(API(cuptiActivityEnableLaunchAttributes)(1));
    OK(API(cuptiActivityEnableLatencyTimestamps)(1));
    OK(API(cuptiActivityEnable)(10));
    rupti_launch_config cfg=CONFIG;
    rupti_runtime_config rt={.grid={2,1,1},.block={8,2,1},.smem=128,.stream=STREAM,
                              .attrs=attrs,.count=4};
    rupti_launch_ex_fn launch=symbol("cuLaunchKernelEx");
    for (U i=0;i<2;++i) OK(launch(&cfg,FUNC,NULL,NULL));
    assert(stats(0)==6);
    for (U i=0;i<2;++i) OK(API(cudaLaunchKernelExC)(&rt,FUNC,NULL));
    no_drops();
    assert(counts[10]==4 && stats(0)==12);
    unavailable=true;
    rupti_launch_config plain=cfg;
    plain.attrs=NULL; plain.count=0;
    for (U i=0;i<2;++i) OK(launch(&plain,(Handle)44,NULL,NULL));
    no_drops();
    assert(counts[10]==6 && stats(0)==18);
    unavailable=false;
    OK(FN(cuModuleUnload,Handle)(FUNC));
    reload=true; kernel_index=0;
    for (U i=0;i<4200;++i) {
        Handle f, owner=(Handle)0x500;
        char name[48]; snprintf(name,sizeof name,"jit-%u",i);
        if (i&1) OK(FN(cuLibraryGetKernel,Handle *,Handle,const char *)(&f,owner,name));
        else OK(API(cuModuleGetFunction)(&f,owner,name));
        OK(launch(&cfg,f,NULL,NULL));
        if (i&1) OK(FN(cuLibraryUnload,Handle)(owner));
        else OK(FN(cuModuleUnload,Handle)(owner));
    }
    no_drops();
    assert(kernel_index==4200);
    OK(API(cuptiActivityDisable)(10));
}
static void memory_test(void) {
    U kinds[]={1,2,45,49};
    for (U i=0;i<4;++i) OK(API(cuptiActivityEnable)(kinds[i]));
    OK(FN(cudaMemcpy,Handle,const void *,size_t,U)(FUNC,FUNC,64,1));
    OK(FN(cudaMemset,Handle,int,size_t)(FUNC,7,64));
    OK(FN(cuMemcpyHtoD_v2,Q,const void *,size_t)(1,FUNC,64));
    OK(FN(cuMemcpyDtoH_v2,Handle,Q,size_t)(FUNC,1,64));
    OK(FN(cuMemcpyDtoD_v2,Q,Q,size_t)(1,2,64));
    OK(FN(cuMemsetD8_v2,Q,uint8_t,size_t)(1,7,64));
    OK(FN(cuMemsetD16_v2,Q,uint16_t,size_t)(1,7,32));
    OK(FN(cuMemsetD32_v2,Q,U,size_t)(1,7,16));
    Handle x;
    OK(FN(cudaMallocAsync,Handle *,size_t,Handle)(&x,64,STREAM));
    OK(FN(cudaFreeAsync,Handle,Handle)(x,STREAM));
    OK(FN(cudaMallocFromPoolAsync,Handle *,size_t,Handle,Handle)(&x,64,FUNC,STREAM));
    OK(FN(cudaFreeAsync,Handle,Handle)(x,STREAM));
    static Q addresses[65536];
    OK(FN(cuMemAllocFromPoolAsync,Q *,size_t,Handle,Handle)(addresses,64,FUNC,STREAM));
    for (U i=1;i<65536;++i) OK(FN(cuMemAllocAsync,Q *,size_t,Handle)(addresses+i,64,STREAM));
    for (U i=0;i<65536;++i) OK(FN(cuMemFreeAsync,Q,Handle)(addresses[i],STREAM));
    no_drops();
    assert(counts[1]==4 && counts[2]==4 && counts[45]==65538 && counts[49]==131076);
}
static void *producer(Handle ignored) { (void)ignored; mark("repeat"); return NULL; }
static void *closer(Handle ignored) {
    (void)ignored;
    OK(hold==1 ? flush(1) : unsubscribe(sub));
    returned=1;
    return NULL;
}
static void concurrency_test(void) {
    size_t n=sizeof n,cap=112,pool=1,zero=0;
    OK(API(cuptiActivitySetAttribute)(0,&n,&cap));
    OK(API(cuptiActivitySetAttribute)(2,&n,&pool));
    assert(API(cuptiActivitySetAttribute)(2,&n,&zero)!=0);
    for (U i=1;i<=2;++i) {
        pthread_t a,b;
        if (i==2) OK(API(cuptiEnableDomain)(1,sub,5));
        hold=i; busy=release=returned=0;
        OK(pthread_create(&a,NULL,producer,NULL));
        while (!busy) sched_yield();
        OK(pthread_create(&b,NULL,closer,NULL));
        usleep(30000);
        assert(!returned);
        release=1;
        OK(pthread_join(a,NULL)); OK(pthread_join(b,NULL));
        if (i==1) assert(counts[12]==12001);
    }
    hold=0;
    U old=callbacks;
    mark("repeat"); no_drops();
    assert(callbacks==old && counts[12]==12003);
}
static atomic_uint received[64];
static U expected_tid, expected_sid, expected_ctx;
static bool capture_launch;
static U api_ids[32], work_ids[32], api_count, work_count;

// Fixed kernel, memory and synchronization layouts carry correlation IDs.
// Check the link even if a memory record arrives before its API record.
static void check_links(void) {
    for (U i=0; i<work_count; ++i) {
        U j=0;
        while (j<api_count && api_ids[j]!=work_ids[i]) ++j;
        assert(work_ids[i] && j<api_count);
    }
    work_count=api_count=0;
}

static void config_done(Handle ctx,U stream,uint8_t *buf,size_t cap,size_t used) {
    assert(!ctx && !stream && used <= cap);
    void *p = NULL;
    int rc;
    while (!(rc = next_record(buf,used,&p))) {
        U k = word(p,0);
        assert(k < 64);
        if (k == 4 || k == 5) {
            assert(api_count<32);
            api_ids[api_count++]=word(p,32);
        } else if (k == 10 || k == 38 || k == 49) {
            assert(work_count<32);
            work_ids[work_count++]=word(p,k==10 ? 92 : k==38 ? 24 : 12);
        }
        if (k == 10) {
            launch_fields(p,capture_launch);
            assert(word(p,44) == expected_ctx && word(p,48) == expected_sid);
        } else if (k == 4 || k == 5 || k == 12) {
            assert(word(p,28) == expected_tid);
        } else if (k == 49) {
            assert(word(p,48)==(U)getpid());
        } else {
            assert(k == 38 && word(p,4) == 4 && wide(p,8) <= wide(p,16));
        }
        ++received[k];
    }
    assert(rc == 12);
    free(buf);
}

static void attributes(void) {
    size_t sizes[] = {8,0,8,0,0,1,0,0,0,1,0,0,0,0,0,1,1,1,1,0,0,4};
    size_t n=1;
    uint8_t pt=2;
    OK(API(cuptiActivityGetAttribute)(9,&n,&pt));
    assert(pt==kernel11);
    size_t large=250;
    n=sizeof large;
    assert(API(cuptiActivitySetAttribute)(2,&n,&large)==1);
    for (U id=0; id<sizeof sizes/sizeof *sizes; ++id) {
        size_t width=sizes[id], n=8, value=width==8 ? 32 : 1, got=0;
        if (!width) {
            assert(API(cuptiActivitySetAttribute)(id,&n,&value)==1);
            assert(API(cuptiActivityGetAttribute)(id,&n,&got)==1);
            continue;
        }
        n=width+1;
        assert(API(cuptiActivitySetAttribute)(id,&n,&value)==1);
        n=width-1;
        assert(API(cuptiActivitySetAttribute)(id,&n,&value)==10);
        assert(API(cuptiActivityGetAttribute)(id,&n,&got)==10 && n==width && !got);
        OK(API(cuptiActivitySetAttribute)(id,&n,&value));
        size_t bad=width==8 ? 0 : 2;
        assert(API(cuptiActivitySetAttribute)(id,&n,&bad)==1);
        OK(API(cuptiActivityGetAttribute)(id,&n,&got));
        assert(n==width && got==value);
    }
    assert(API(cuptiSetThreadIdType)(2)==1);
    assert(API(cuptiActivityEnableLatencyTimestamps)(2)==1);
    assert(API(cuptiActivityEnableLaunchAttributes)(2)==1);
    assert(API(cuptiActivityEnableAllSyncRecords)(2)==1);
    OK(API(cuptiFinalize)());
}

static void set_flag(U id, uint8_t flag) {
    size_t width=1;
    OK(API(cuptiActivitySetAttribute)(id,&width,&flag));
}
static U events, syncs, kernels, frame_ids[8], frames, batches;
static Q event_time;
static bool check_zero=true, forced;
static U query_id, query_sid, api_corr, sync_corr;
static void exact_request(uint8_t **data,size_t *cap,size_t *limit) {
    *cap=4096; *limit=0;
    *data=malloc(*cap);
    assert(*data);
    memset(*data,0xaa,*cap);
}
static void exact_done(Handle ctx,U stream,uint8_t *buf,size_t cap,size_t used) {
    assert(!ctx && !stream && cap==4096 && used<=512);
    ++batches;
    for (size_t i=used;i<cap;i++) assert(buf[i]==(check_zero ? 0 : 0xaa));
    void *p=NULL;
    int rc;
    while (!(rc=next_record(buf,used,&p))) {
        U k=word(p,0);
        if (k==36) { ++events; event_time=wide(p,40); }
        else if (k==38) {
            if (query_id) {
                assert(word(p,4)==3 && word(p,32)==query_sid);
                sync_corr=word(p,24);
            }
            ++syncs;
        }
        else if (k==10) {
            ++kernels;
            if (forced) assert(!wide(p,16) && !wide(p,24));
        } else {
            assert((k==4 || k==5) && frames<8);
            if (query_id) {
                assert(word(p,4)==query_id);
                api_corr=word(p,32);
            }
            frame_ids[frames++]=word(p,28);
        }
    }
    assert(rc==12);
    free(buf);
}
static void exact_setup(void) {
    size_t n=sizeof(size_t), cap=512, one=1;
    OK(API(cuptiActivitySetAttribute)(0,&n,&cap));
    OK(API(cuptiActivitySetAttribute)(2,&n,&one));
    OK(API(cuptiActivityRegisterCallbacks)(exact_request,exact_done));
}
static void query_scope(void) {
    void (*frame)(U,U,U,const void *,int)=dlsym(driver,"mock_frame");
    Handle ctx=(Handle)8;
    U def, legacy, collision;
    OK(API(cuptiGetStreamId)(ctx,NULL,&def));
    OK(API(cuptiGetStreamId)(ctx,(Handle)1,&legacy));
    OK(API(cuptiGetStreamId)(ctx,STREAM,&collision));
    assert(def && def==legacy && collision && collision!=def);
    const U ids[]={125,439,132,240};
    for (U i=0;i<(private_mode ? 4u : 1u);++i) {
        U dom=i<2 ? 6 : 7;
        query_id=ids[i];
        if (dom==6) OK(API(cuptiActivityEnableDriverApi)(query_id,1));
        else OK(API(cuptiActivityEnableRuntimeApi)(query_id,1));
        const Handle streams[]={QUERY_STREAM,STREAM,NULL};
        for (U j=0;j<2+(i&1);++j) {
            Handle stream=streams[j];
            OK(API(cuptiGetStreamIdEx)(ctx,stream,stream==NULL,&query_sid));
            assert(query_sid && query_sid!=def && (query_sid==collision)==(j==1));
            U before=syncs;
            frames=api_corr=sync_corr=0;
            if (private_mode) {
                frame(dom,query_id,0,&stream,0);
                frame(dom,query_id,1,&stream,0);
            } else OK(FN(cuStreamQuery,Handle)(stream));
            OK(API(cuptiActivityFlush)(ctx,def,0));
            assert(!frames && syncs==before);
            OK(API(cuptiActivityFlush)(ctx,query_sid,0));
            assert(frames==1 && syncs==before+1 && api_corr && api_corr==sync_corr);
        }
    }
    query_id=frames=0;
}

static void destroy_other_context(Handle live, Handle stream) {
    void (*frame)(U,U,U,const void *,int)=dlsym(driver,"mock_frame");
    Handle ctx=(Handle)8;
    assert(live && live!=ctx);
    OK(API(cuptiGetStreamId)(live,stream,&query_sid));
    const U destroy[]={11,322};
    for (U i=0;i<2;++i) {
        U def, after, next, old_ctx, new_ctx, before=syncs;
        OK(API(cuptiGetContextId)(ctx,&old_ctx));
        frames=api_corr=sync_corr=0;
        OK(API(cuptiGetStreamId)(ctx,NULL,&def));
        frame(6,query_id,0,&stream,0);
        frame(6,query_id,1,&stream,0);
        frame(6,destroy[i],0,&ctx,0);
        frame(6,destroy[i],1,&ctx,0);
        OK(API(cuptiGetContextId)(ctx,&new_ctx));
        assert(old_ctx!=query_sid && new_ctx!=old_ctx);
        OK(API(cuptiGetStreamId)(ctx,NULL,&next));
        OK(API(cuptiGetStreamId)(live,stream,&after));
        assert(def && next!=def && after==query_sid && !frames && syncs==before);
        OK(API(cuptiActivityFlush)(live,after,0));
        assert(frames==1 && syncs==before+1 && api_corr && api_corr==sync_corr);
    }
}

static void registry_scope(Handle live) {
    void (*frame)(U,U,U,const void *,int)=dlsym(driver,"mock_frame");
    int (*bind)(Handle)=dlsym(driver,"cuCtxSetCurrent");
    Handle stream=STREAM;
    OK(bind(live));
    exact_setup();
    OK(API(cuptiActivityEnable)(38));
    query_id=125;
    OK(API(cuptiActivityEnableDriverApi)(query_id,1));
    destroy_other_context(live,(Handle)8);
    destroy_other_context(live,stream);

    // Fill a registry shard. The same key in the default-stream namespace
    // hashes to that full shard, without relying on a particular hash function.
    frames=api_corr=sync_corr=0;
    U before=syncs, out=UINT32_MAX;
    frame(6,query_id,0,&stream,0);
    frame(6,query_id,1,&stream,0);
    for (Q h=0x100000; ; ++h) {
        assert(h<=0x110000);
        U id;
        int rc=API(cuptiGetStreamId)(live,(Handle)h,&id);
        if (!rc) { assert(id); continue; }
        assert(rc==12);
        assert(API(cuptiGetStreamId)((Handle)h,NULL,&out)==12 && out==UINT32_MAX);
        assert(API(cuptiGetStreamId)((Handle)h,(Handle)1,&out)==12 && out==UINT32_MAX);
        break;
    }
    OK(API(cuptiActivityFlush)(live,out,0));
    assert(!frames && syncs==before);
    OK(API(cuptiActivityFlush)(live,query_sid,0));
    assert(frames==1 && syncs==before+1 && api_corr && api_corr==sync_corr);
    no_drops();
    OK(API(cuptiFinalize)());
}

static void query_defaults(void) {
    void (*pending)(int)=dlsym(driver,"set_pending");
    void (*frame)(U,U,U,const void *,int)=dlsym(driver,"mock_frame");
    assert(pending && frame);
    exact_setup();
    OK(API(cuptiActivityEnable)(38));
    uint8_t flag=2;
    size_t width=1;
    OK(API(cuptiActivityGetAttribute)(5,&width,&flag));
    assert(!flag);
    for (U i=0;i<3;++i) {
        if (i) OK(API(cuptiActivityEnableAllSyncRecords)(i==2));
        OK(API(cuptiActivityGetAttribute)(16,&width,&flag));
        assert(flag==(i!=1));
        Q ptr=0;
        U before=syncs;
        if (private_mode) {
            Q alloc[]={(Q)&ptr,0};
            frame(6,243,0,alloc,0); frame(6,243,1,alloc,1);
        } else assert(FN(cuMemAlloc_v2,Q *,size_t)(&ptr,0)==1);
        OK(flush(0));
        assert(syncs==before);
        if (private_mode) {
            Handle event=FUNC, stream=STREAM;
            frame(6,120,0,&event,0); frame(6,120,1,&event,600);
            frame(6,125,0,&stream,0); frame(6,125,1,&stream,600);
        } else {
            pending(1);
            assert(FN(cuEventQuery,Handle)(FUNC)==600);
            assert(FN(cuStreamQuery,Handle)(STREAM)==600);
            pending(0);
        }
        OK(flush(0));
        assert(syncs==before+(i==1 ? 0 : 2));
    }
    // Sixteen sync records exceed the write window on both profiles.
    U first=batches, before=syncs;
    Handle stream=QUERY_STREAM;
    for (U i=0;i<16;++i) {
        if (private_mode) {
            frame(6,125,0,&stream,0); frame(6,125,1,&stream,0);
        } else OK(FN(cuStreamQuery,Handle)(stream));
    }
    OK(flush(0));
    assert(syncs==before+16 && batches==first+2);
    set_flag(5,1);
    check_zero=false;
    query_scope();
    no_drops();
    OK(API(cuptiActivityEnableAllSyncRecords)(0));
    OK(API(cuptiFinalize)());
    check_zero=true;
}

static void exact_sync(void) {
    void (*pending)(int)=dlsym(driver,"set_pending");
    void (*frame)(U,U,U,const void *,int)=dlsym(driver,"mock_frame");
    assert(pending && frame);
    exact_setup();
    OK(API(cuptiActivityEnable)(36));
    OK(API(cuptiActivityEnable)(38));
    Handle args[] = {FUNC,STREAM};
    for (U i=0;i<2;i++) {
        check_zero=!i;
        set_flag(5,i);
        set_flag(16,i);
        set_flag(17,i);
        U before=syncs;
        Q ptr;
        if (private_mode) {
            frame(6,243,0,args,0); frame(6,243,1,args,1);
            frame(6,121,0,args,0); frame(6,121,1,args,1);
            frame(6,324,0,args,0); frame(6,324,1,args,1);
        } else {
            assert(FN(cuMemAlloc_v2,Q *,size_t)(&ptr,0)==1);
            assert(FN(cuMemcpy,Q,Q,size_t)(0,1,1)==1);
        }
        OK(flush(0));
        assert(syncs==before);
        if (private_mode) {
            frame(6,119,0,args,0); frame(6,119,1,args,0);
            frame(6,120,0,args,0); frame(6,120,1,args,600);
            frame(6,125,0,args+1,0); frame(6,125,1,args+1,600);
            frame(6,303,0,args,0); frame(6,303,1,args,0);
            frame(6,324,0,args,0); frame(6,324,1,args,0);
            Q copy[]={1,1,1};
            frame(6,305,0,copy,0); frame(6,305,1,copy,0);
        } else {
            OK(FN(cuEventRecord,Handle,Handle)(FUNC,STREAM));
            pending(1);
            assert(FN(cuEventQuery,Handle)(FUNC)==600);
            assert(FN(cuStreamQuery,Handle)(STREAM)==600);
            pending(0);
            Handle popped;
            OK(FN(cuCtxPopCurrent_v2,Handle *)(&popped));
            OK(FN(cuMemcpy,Q,Q,size_t)(1,1,1));
            OK(FN(cuCtxSetCurrent,Handle)((Handle)8));
        }
        OK(flush(0));
        assert(events==i+1 && !!event_time==i);
        assert(syncs==before+i*5);
        if (private_mode) {
            frame(6,120,0,args,0); frame(6,120,1,args,0);
            frame(6,125,0,args+1,0); frame(6,125,1,args+1,0);
        } else {
            OK(FN(cuEventQuery,Handle)(FUNC));
            OK(FN(cuStreamQuery,Handle)(STREAM));
        }
        OK(flush(0));
        assert(syncs==before+2+i*5);
    }
    if (private_mode) {
        void (*kernel)(Handle)=dlsym(driver,"mock_kernel");
        U sid;
        assert(kernel);
        OK(API(cuptiActivityEnable)(10));
        OK(API(cuptiActivityEnableDriverApi)(652,1));
        OK(API(cuptiGetStreamId)((Handle)8,NULL,&sid));
        assert(sid);
        kernel(NULL);
        OK(API(cuptiActivityFlush)((Handle)8,sid,0));
        assert(kernels==1 && frames==1);
        frames=0;
        no_drops();
    } else {
        OK(API(cuptiActivityEnable)(10));
        rupti_launch_config cfg=CONFIG;
        rupti_launch_ex_fn launch=symbol("cuLaunchKernelEx");
        U sid;
        OK(API(cuptiGetStreamId)((Handle)8,STREAM,&sid));
        pending(1);
        forced=true;
        for (int all=0;all<2;all++) {
            OK(launch(&cfg,FUNC,NULL,NULL));
            OK(all ? flush(0) : API(cuptiActivityFlush)((Handle)8,sid,0));
            assert(kernels==(U)all);
            OK(all ? flush(1) : API(cuptiActivityFlush)((Handle)8,sid,1));
            assert(kernels==(U)all+1);
        }
        pending(0);
        forced=false;
        no_drops();
        assert(kernels==2);
    }
    OK(API(cuptiFinalize)());
    check_zero=true;
}
static pthread_barrier_t modes;
static U expected[3];
static void *thread_frames(void *unused) {
    (void)unused;
    for (U i=0;i<3;i++) {
        pthread_barrier_wait(&modes);
        expected[i]=i==1 ? (U)gettid() : (U)pthread_self();
        OK(FN(cuCtxSynchronize,void)());
        pthread_barrier_wait(&modes);
    }
    return NULL;
}
// Change the mode after the public wrapper has entered the API frame.
// The new mode must first appear in the following call.
static void switch_on_entry(Handle user,U domain,U id,const Info *info) {
    assert(!user && domain==1 && id==17 && info);
    if (!info->site) OK(API(cuptiSetThreadIdType)(1));
}

static void thread_test(void) {
    exact_setup();
    if (private_mode) {
        void (*frame)(U,U,U,const void *,int)=dlsym(driver,"mock_frame");
        OK(API(cuptiActivityEnable)(5));
        OK(API(cuptiActivityEnableRuntimeApi)(10,1));
        OK(API(cuptiActivityEnableRuntimeApi)(11,1));
        frame(7,10,0,NULL,0);
        OK(API(cuptiSetThreadIdType)(1));
        frame(7,11,0,NULL,0);
        OK(API(cuptiSetThreadIdType)(0));
        frame(7,11,1,NULL,0);
        OK(API(cuptiSetThreadIdType)(1));
        frame(7,10,1,NULL,0);
        OK(flush(0));
        assert(frames==2 && frame_ids[0]==(U)gettid() && frame_ids[1]==(U)pthread_self());
    } else {
        OK(API(cuptiActivityEnableDriverApi)(17,1));
        for (U pt=0;pt<2;pt++) {
            set_flag(9,pt);
            frames=batches=0;
            pthread_t producer;
            OK(pthread_barrier_init(&modes,NULL,2));
            OK(pthread_create(&producer,NULL,thread_frames,NULL));
            for (U i=0;i<3;i++) {
                U mode=i==1;
                size_t width=4;
                OK(API(cuptiActivitySetAttribute)(21,&width,&mode));
                pthread_barrier_wait(&modes);
                pthread_barrier_wait(&modes);
            }
            OK(pthread_join(producer,NULL));
            OK(pthread_barrier_destroy(&modes));
            OK(FN(cuCtxSynchronize,void)());
            OK(flush(0));
            assert(frames==4 && batches==1+pt && !memcmp(expected,frame_ids,sizeof expected));
            assert(frame_ids[3]==(U)pthread_self());
        }
        frames=0;
        OK(API(cuptiSubscribe)(&sub,switch_on_entry,NULL));
        OK(API(cuptiEnableCallback)(1,sub,1,17));
        OK(FN(cuCtxSynchronize,void)());
        OK(FN(cuCtxSynchronize,void)());
        OK(flush(0));
        assert(frames==2 && frame_ids[0]==(U)pthread_self() && frame_ids[1]==(U)gettid());
        OK(unsubscribe(sub));
    }
    OK(API(cuptiFinalize)());
}

static void config_test(void) {
    attributes();
    OK(API(cuptiActivityRegisterCallbacks)(request,config_done));
    OK(API(cuptiActivityEnable)(10));
    OK(API(cuptiActivityEnableDriverApi)(652,1));
    Handle a=(Handle)8, b=(Handle)0x100000009ULL;
    rupti_launch_config cfg=CONFIG;
    rupti_launch_ex_fn launch=symbol("cuLaunchKernelEx");
    U sid[2], ctx[2];
    for (U i=0;i<2;++i) {
        Handle c=i ? b : a;
        cfg.stream=i ? QUERY_STREAM : STREAM;
        OK(FN(cuCtxSetCurrent,Handle)(c));
        OK(API(cuptiGetContextId)(c,&ctx[i]));
        OK(API(cuptiGetStreamId)(c,cfg.stream,&sid[i]));
        OK(API(cuptiSetThreadIdType)(i));
        U mode=2;
        OK(API(cuptiGetThreadIdType)(&mode));
        assert(mode==i);
        set_flag(18,i);
        set_flag(15,i);
        OK(launch(&cfg,FUNC,NULL,NULL));
    }
    assert(sid[0]!=sid[1] && ctx[0]!=ctx[1]);
    OK(API(cuptiActivityFlush)(a,sid[1],1));
    assert(!received[4] && !received[10]);
    // An unavailable split buffer leaves the original records retryable.
    deny_request=true;
    assert(API(cuptiActivityFlush)(a,sid[0],0)==12);
    deny_request=false;
    assert(!received[4] && !received[10]);
    for (U i=0;i<2;++i) {
        expected_ctx=ctx[i]; expected_sid=sid[i]; capture_launch=i;
        expected_tid=i ? (U)gettid() : (U)pthread_self();
        OK(API(cuptiActivityFlush)(i ? b : a,sid[i],!i));
        assert(received[4]==i+1 && received[10]==i+1);
        check_links();
    }
    OK(API(cuptiActivityFlush)(NULL,0,0));
    assert(received[4]==2 && received[10]==2);
    OK(FN(cuCtxSetCurrent,Handle)(a));
    // The API record fills the only slot. A flush of b must leave the
    // completed kernel queued until its own stream is selected.
    max_records=1;
    size_t width=sizeof(size_t), limit=1;
    OK(API(cuptiActivitySetAttribute)(2,&width,&limit));
    cfg.stream=STREAM;
    OK(launch(&cfg,FUNC,NULL,NULL));
    OK(API(cuptiActivityFlush)(b,0,1));
    assert(received[4]==2 && received[10]==2);
    expected_ctx=ctx[0]; expected_sid=sid[0];
    OK(API(cuptiActivityFlush)(NULL,sid[0],0));
    assert(received[4]==3 && received[10]==3);
    check_links();
    max_records=0;
    no_drops();
    limit=64;
    OK(API(cuptiActivitySetAttribute)(2,&width,&limit));
    cfg.stream=NULL;
    OK(API(cuptiGetStreamId)(a,NULL,&expected_sid));
    assert(expected_sid);
    OK(launch(&cfg,FUNC,NULL,NULL));
    OK(API(cuptiActivityFlush)(a,expected_sid,0));
    assert(received[4]==4 && received[10]==4);
    check_links();
    OK(API(cuptiActivityEnable)(49));
    OK(API(cuptiActivityEnableDriverApi)(243,1));
    OK(API(cuptiActivityEnableDriverApi)(245,1));
    OK(API(cuptiActivityEnableDriverApi)(280,1));
    OK(API(cuptiActivityEnableDriverApi)(17,1));
    OK(API(cuptiActivityEnable)(38));
    OK(API(cuptiActivityEnable)(12));
    OK(API(cuptiActivityEnableRuntimeApi)(430,1));
    for (U i=0;i<2;++i) {
        expected_tid=i ? (U)gettid() : (U)pthread_self();
        OK(API(cuptiSetThreadIdType)(i));
        OK(API(cuptiActivityEnableAllSyncRecords)(i));
        Q ptr;
        OK(FN(cuMemAlloc_v2,Q *,size_t)(&ptr,64));
        OK(FN(cuMemcpyDtoD_v2,Q,Q,size_t)(ptr,ptr,64));
        OK(FN(cuMemFree_v2,Q)(ptr));
        OK(FN(cuCtxSynchronize,void)());
        expected_ctx=ctx[0]; expected_sid=sid[0];
        rupti_runtime_config rt={.grid={2,1,1},.block={8,2,1},.smem=128,.stream=STREAM,
                                  .attrs=attrs,.count=4};
        OK(API(cudaLaunchKernelExC)(&rt,FUNC,NULL));
        mark("thread");
        OK(flush(0));
        assert(received[49]==2*(i+1));
        check_links();
        assert(received[38]==(i ? 5u : 1u) && received[12]==i+1 && received[5]==i+1);
    }
    no_drops();
    OK(API(cuptiActivityFlushPeriod)(UINT32_MAX));
    OK(API(cuptiActivityFlushPeriod)(20));
    mark("periodic");
    for (U i=0;i<200 && received[12]==2;++i) usleep(5000);
    assert(received[12]==3);
    mark("periodic again");
    for (U i=0;i<200 && received[12]==3;++i) usleep(5000);
    assert(received[12]==4);
    pid_t child=fork();
    assert(child>=0);
    if (!child) _exit(API(cuptiActivityFlushPeriod)(0)==12 && flush(0)==12 ? 0 : 1);
    int status;
    assert(waitpid(child,&status,0)==child && status==0);
    OK(API(cuptiActivityFlushPeriod)(0));
    mark("manual");
    usleep(100000);
    assert(received[12]==4);
    OK(flush(0));
    assert(received[12]==5);
    OK(API(cuptiActivityFlushPeriod)(UINT32_MAX));
    OK(API(cuptiFinalize)());
}
int main(int argc,char **argv) {
    assert(argc==5 && !getenv("LD_PRELOAD"));
    alarm(45);
    driver=dlopen(argv[1],RTLD_NOW|RTLD_LOCAL); assert(driver);
    Handle runtime=dlopen(argv[2],RTLD_NOW|RTLD_LOCAL); assert(runtime);
    int (*get)(const void **,const uint8_t *)=dlsym(driver,"cuGetExportTable");
    int (*context)(Handle *)=dlsym(driver,"cuCtxGetCurrent");
    Handle ctx;
    OK(context(&ctx)); assert(ctx==(Handle)8);
    int (*create)(Handle *,U,int)=dlsym(driver,"cuCtxCreate_v2");
    int (*bind)(Handle)=dlsym(driver,"cuCtxSetCurrent");
    Handle preexisting;
    OK(create(&preexisting,0,1)); OK(bind(ctx));
    const void *table;
    uint8_t uuid[16]={0xcc};
    OK(get(&table,uuid));
    void (*launch)(void)=((Handle *)table)[1];
    stats=dlsym(driver,"stats");
    launch();
    lib=dlopen(argv[3],RTLD_NOW|RTLD_LOCAL); assert(lib);
    next_record=symbol("cuptiActivityGetNextRecord");
    flush=symbol("cuptiActivityFlushAll");
    unsubscribe=symbol("cuptiUnsubscribe");
    mark=symbol("nvtxMarkA");
    U version;
    OK(API(cuptiGetVersion)(&version));
    kernel11=version!=24;
    assert(flush(0)==7 && API(cuptiActivityFlush)(ctx,0,1)==7);
    expected_shared=4096;
    private_mode=!strcmp(argv[4],"private");
    query_defaults();  // initial state
    query_defaults();  // reset after explicitly disabling all-sync
    if (private_mode) private_test(launch);
    else {
        attach(); contexts_test(); kernels_test(); memory_test();
        Handle clone;
        OK(API(cuptiEnableDomain)(1,sub,3));
        OK(API(cuGraphClone)(&clone,FUNC));
        assert(notices[11]==1 && notices[20]==257);
        OK(API(cuptiActivityEnable)(12));
        for (U i=0;i<12000;++i) mark("repeat");
        no_drops(); assert(counts[12]==12000 && first_marker);
        concurrency_test();
        OK(API(cuptiFinalize)());
        attach();
        uint64_t (*range_start)(const char *)=(uint64_t (*)(const char *))symbol("nvtxRangeStartA");
        void (*range_end)(uint64_t)=(void (*)(uint64_t))symbol("nvtxRangeEnd");
        int (*range_pop)(void)=(int (*)(void))symbol("nvtxRangePop");
        // Issue #36: range started before enabling marker activity must NOT emit orphan END.
        uint64_t pre_range=range_start("pre_window_range");
        OK(API(cuptiActivityEnable)(12));
        (void)range_pop(); // cross-window pop at depth 0 must NOT inflate dropped records
        range_end(pre_range); // orphan END must be suppressed
        no_drops();
        assert(marker_ends==0 && counts[12]==12003);
        // Valid in-window START/END pair emits exactly 1 START + 1 END; duplicate END suppressed.
        uint64_t live_range=range_start("in_window_range");
        range_end(live_range);
        range_end(live_range);
        no_drops();
        assert(marker_starts==1 && marker_ends==1 && counts[12]==12005);
        // High-cardinality (>5,000 unique labels) must NOT degrade to "<marker>" or inflate drops.
        for (U i=0;i<5000;++i) {
            char name[48]; snprintf(name,sizeof name,"fresh-%u-layer-%u",i,i%17); mark(name);
        }
        no_drops(); assert(counts[12]==12005+5000);
        // Cross-session orphan END after cuptiFinalize() must also be suppressed.
        uint64_t cross_range=range_start("cross_session_range");
        no_drops(); assert(marker_starts==2 && counts[12]==12006+5000);
        OK(unsubscribe(sub)); OK(API(cuptiFinalize)());
        attach(); OK(API(cuptiActivityEnable)(12));
        range_end(cross_range);
        no_drops(); assert(marker_ends==1 && counts[12]==12006+5000);
        OK(unsubscribe(sub)); OK(API(cuptiFinalize)());
        config_test();
    }
    exact_sync();
    thread_test();
    if (private_mode) registry_scope(preexisting);
    printf("CUPTI %s parity passed\n",argv[4]);
}
#endif
