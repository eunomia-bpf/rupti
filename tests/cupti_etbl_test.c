// Exercise export-table registration and replay without a CUDA installation.
#include "cupti_test.h"
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <time.h>

typedef void (*Callback)(void *, U, U, const void *);
#ifdef ETBL_DRIVER
static Callback callback;
static _Atomic unsigned char enabled[25][1024];
static _Atomic U waits, queries, pins, ring_allocs, ring_frees, qmd_gpu_writes;
#define GPU_BASE UINT64_C(0x2150000000)
static U sm(void) { return getenv("RUPTI_TEST_SM") ? atoi(getenv("RUPTI_TEST_SM")) : 120; }
static _Alignas(32) unsigned char ring[65536 * 32];

int cuCtxGetCurrent(Handle *out) { *out = (Handle)8; return 0; }
int cuCtxGetDevice(int *out) { *out = 0; return 0; }
int cuDeviceGetAttribute(int *out, int attr, int dev) {
  assert(!dev && (attr == 75 || attr == 76));
  *out = attr == 75 ? sm()/10 : sm()%10;
  return 0;
}
int cuFuncGetName(const char **out, Handle f) {
  if (f == (Handle)44) { *out = "updated"; return 0; }
  if (f != FUNC) return 1;
  *out = "graph_kernel";
  return 0;
}
int cuFuncGetAttribute(int *out, int attr, Handle f) {
  assert(f == FUNC || f == (Handle)44);
  if (attr != 1) return 1;
  ++queries;
  *out = 2048;
  return 0;
}
int cuStreamIsCapturing(Handle stream, int *state) {
  *state = (stream == (Handle)19) ? 1 : 0;
  return 0;
}
int cuMemHostAlloc(Handle *out, size_t bytes, U flags) {
  if (bytes == 512) { atomic_fetch_add(&pins, 1); *out = calloc(1, bytes); return !*out; }
  assert(bytes == sizeof ring && flags == 2);
  atomic_fetch_add(&ring_allocs, 1);
  *out = ring;
  return 0;
}
int cuMemHostGetDevicePointer_v2(Q *out, Handle host, U flags) {
  assert(!flags);
  *out = host == ring ? GPU_BASE : (uintptr_t)host;
  if (host == ring && getenv("RUPTI_TEST_HIGH_VA")) *out |= UINT64_C(1) << 44;
  return 0;
}
int cuMemFreeHost(Handle host) {
  if (host == ring) { atomic_fetch_add(&ring_frees, 1); return 0; }
  assert(atomic_load(&pins));
  atomic_fetch_sub(&pins, 1);
  free(host);
  return 0;
}
U pinned_rows(void) { return atomic_load(&pins); }
U ring_alloc_count(void) { return atomic_load(&ring_allocs); }
U ring_free_count(void) { return atomic_load(&ring_frees); }
U qmd_write_count(void) { return atomic_load(&qmd_gpu_writes); }
U cb_is_enabled(U dom, U id) { return atomic_load(&enabled[dom][id]); }
static int subscribe(U *h, Callback cb, void *data) {
  assert(!data);
  callback = cb;
  *h = 1;
  return 0;
}
static int enable(U on, U h, U dom, U id) {
  assert(h == 1 && dom < 25 && id < 1024);
  atomic_store(&enabled[dom][id], (unsigned char)on);
  return 0;
}
static int domain(U on, U h, U dom) {
  assert(h == 1 && dom < 25);
  for (U i = 0; i < 1024; ++i) atomic_store(&enabled[dom][i], (unsigned char)on);
  return 0;
}
static int all(U on, U h) {
  assert(h == 1);
  for (U d = 0; d < 25; ++d)
    for (U i = 0; i < 1024; ++i) atomic_store(&enabled[d][i], (unsigned char)on);
  return 0;
}
static int feature(U on, U h, U id) { return !on || h != 1 || id > 7; }
static int timer(int dev, Q *out) {
  struct timespec t;
  assert(dev == 0 && !clock_gettime(CLOCK_MONOTONIC, &t));
  *out = (Q)t.tv_sec * 1000000000 + t.tv_nsec;
  return 0;
}
static int wait_idle(Handle *pb, Handle ctx) { assert(pb && ctx); ++waits; return 0; }
static int release(Handle ctx, U engine, Handle *pb, Q addr) {
  assert(ctx && pb && (engine == 0 || engine == 2 || engine == 6));
  Q *words = (Q *)(ring + (addr - GPU_BASE));
  timer(0, &words[1]);
  words[0] = 1;
  return 0;
}
static int setup(Handle ctx, U flag) { return !ctx || !flag; }
static int load(Handle ctx, Handle *out, const void *data, U a, U b, U c) {
  assert(ctx && data && !a && !b && !c);
  U elf;
  memcpy(&elf, (const char *)data + 48, 4);
  U base = sm() / 10;
  assert(((elf >> 8) & 255) == (base == 7 ? 70 : sm() == 89 ? 89 : base * 10));
  *out = (Handle)42;
  return 0;
}
static int function(Handle ctx, Handle module, const char *name, Handle *out) {
  assert(ctx && module && name);
  *out = (Handle)99;
  return 0;
}
static int address(Handle f, Q *out) { assert(f); *out = 0x10000; return 0; }
static int write_stamp(Handle ctx, Handle *pb, Q addr, const void *data, U size, U flags) {
  assert(ctx && pb && addr && (size == 4 || size == 8) && !flags);
  if (size == 8) {
    Q dst;
    memcpy(&dst, data, sizeof dst);
    if (dst >= GPU_BASE && dst + 24 <= GPU_BASE + sizeof ring) {
      Q *stamp = (Q *)(ring + (dst - GPU_BASE));
      timer(0, stamp);
      stamp[2] = *stamp + 100;
      return 0;
    }
  }
  atomic_fetch_add(&qmd_gpu_writes, 1);
  return 0;
}
int cuGetExportTable(const void **out, const uint8_t *uuid) {
  static void *tc[] = {(Handle)80, [3] = subscribe, [6] = enable, domain, all, feature};
  static void *pb[] = {(Handle)240, [5] = wait_idle, [29] = release};
  static void *pt[] = {(Handle)56, [6] = timer};
  static void *cbl[] = {(Handle)0x248, [72] = setup};
  static void *mod[] = {(Handle)0x140, [6] = function, [28] = load, [39] = address};
  static void *writer[10] = {(Handle)0x50, [3] = write_stamp};
  switch (uuid[0]) {
  case 0x2c: *out = tc; break;
  case 0xa6: *out = pb; break;
  case 0xb1: *out = pt; break;
  case 0x21: *out = cbl; break;
  case 0x6e: *out = mod; break;
  case 0x35: *out = writer; break;
  default: return 1;
  }
  return 0;
}
void fire(U d, U id, const void *data) {
  assert(callback && atomic_load(&enabled[d][id]));
  callback(NULL, d, id, data);
}
void check_driver(void) { assert(!atomic_load(&waits) && atomic_load(&queries) == 1); }
#else
void fire(U, U, const void *);
void check_driver(void);
U ring_alloc_count(void);
U ring_free_count(void);
U qmd_write_count(void);
U cb_is_enabled(U, U);
static _Atomic U counts[40], sync_types[5], runtime[1024];
static _Atomic Q last_memset_bytes;
static _Atomic U last_memset_val;
static _Atomic U last_k_gx, last_k_gy, last_k_gz, last_k_bx, last_k_by, last_k_bz, last_k_smem;
static void request(uint8_t **out, size_t *size, size_t *limit) {
  *limit = 0;
  *size = 65536;
  *out = malloc(*size);
  assert(*out);
}
static U word(const void *p, size_t off) {
  U v;
  memcpy(&v, (const char *)p + off, sizeof v);
  return v;
}
static void done(Handle ctx, U stream, uint8_t *buf, size_t cap, size_t used) {
  assert(!ctx && !stream && used <= cap);
  for (void *p = NULL; !cuptiActivityGetNextRecord(buf, used, &p);) {
    U kind = word(p, 0), stream, event;
    assert(!cuptiGetStreamId(NULL, STREAM, &stream));
    assert(!cuptiGetGraphId((Handle)77, &event));
    assert(kind < 40);
    if (kind == 10) {
      const char *name;
      memcpy(&name, (char *)p + 104, sizeof name);
      assert(!strcmp(name, "graph_kernel"));
      U kidx = atomic_load(&counts[10]);
      atomic_store(&last_k_gx, word(p, 52));
      atomic_store(&last_k_gy, word(p, 56));
      atomic_store(&last_k_gz, word(p, 60));
      atomic_store(&last_k_bx, word(p, 64));
      atomic_store(&last_k_by, word(p, 68));
      atomic_store(&last_k_bz, word(p, 72));
      atomic_store(&last_k_smem, word(p, 80));
      if (kidx < 5240) {
        assert(word(p, 76) == 2048 && !word(p, 80));
        assert(word(p, 156) && word(p, 144));
        U dims[] = {7, 2, 3, 32, 4, 2};
        for (U i = 0; i < 6; ++i)
          assert(word(p, 52 + 4 * i) == (kidx % 131 == 130 ? 1 : dims[i]));
      }
    } else if (kind == 38) {
      U type = word(p, 4);
      assert(type && type <= 4);
      assert(word(p, 32) == (type == 1 || type == 4 ? UINT32_MAX : stream));
      assert(word(p, 36) == (type <= 2 ? event : UINT32_MAX));
      ++sync_types[type];
    } else if (kind == 5) {
      assert(word(p, 4) < 1024);
      ++runtime[word(p, 4)];
    } else if (kind == 36) {
      assert(word(p, 16) == event && word(p, 12) == stream);
    } else if (kind == 1) {
      assert(word(p, 8) == 4096);
    } else {
      assert(kind == 2);
      Q b = 0;
      memcpy(&b, (const char *)p + 8, 8);
      atomic_store(&last_memset_bytes, b);
      atomic_store(&last_memset_val, word(p, 4));
    }
    atomic_fetch_add(&counts[kind], 1);
  }
  free(buf);
}
static void api(U d, U id, U exit_site, const void *args) {
  Q data[15] = {[0] = sizeof data, [7] = (Q)args, [8] = 8, [10] = id | ((Q)exit_site << 32)};
  fire(d, id, data);
}
static void call(U d, U id, const void *args) {
  api(d, id, 0, args);
  api(d, id, 1, args);
}
static void sync_test(void) {
  const U ids[][11] = {{119,441,587,588,121,295,436,126,440,17,800},
                       {135,242,370,371,137,147,247,131,239,165,126}};
  Q event[] = {77,9,1}, wait[] = {9,77,0};
  for (U d = 0; d < 2; ++d)
    for (U i = 0; i < 11; ++i)
      call(d + 6, ids[d][i], i < 5 ? event : wait);
  assert(!cuptiActivityFlushAll(1));
  assert(counts[36] == 8 && counts[38] == 14);
  assert(sync_types[1] == 2 && sync_types[2] == 4 && sync_types[3] == 4 && sync_types[4] == 4);
}
static void replay(U ver) {
  Q args[] = {1018, 9};
  Handle pb = STREAM;
  api(7, 311, 0, args);
  api(6, 514, 0, args);
  for (U n = 0; n < 131; ++n) {
    U qmd[64] = {0};
    U g = ver == 5 ? 39 : ver == 3 ? 12 : 32;
    qmd[ver == 5 ? 42 : ver == 3 ? 32 : 48] = 0x1000;
    if (n != 130) {
      qmd[g] = 7; qmd[g+1] = 0xffff0002; qmd[g+2] = 0xffff0003;
      if (ver == 3) {
        qmd[18] = (32 << 16) | 0xff; qmd[19] = (2 << 16) | 4;
      } else {
        U b = ver == 5 ? 34 : 36;
        qmd[b] = (4 << 16) | 32; qmd[b+1] = 0xff02;
      }
    }
    if (ver == 5) qmd[36] = 768; // 96 KiB total, not the dynamic allocation.
    Q node[] = {0, 8, 9, (Q)FUNC, (Q)qmd, 1, 0x01010000 | ver, (Q)&pb, 9};
    fire(11, 3, node);
    if (n < 13) { // 520 duplicate eager notifications over 40 replays.
      Q duplicate[9] = {[1] = 8, [6] = (Q)&pb};
      fire(3, 1, duplicate); fire(3, 4, duplicate); fire(3, 5, duplicate);
    }
  }
  for (U i = 0; i < 12; ++i) {
    Q fill[10] = {[1] = 8, [2] = 9, [5] = 4, [6] = 32, [9] = (Q)&pb};
    fire(9, 3, fill); fire(9, 1, fill);
    fill[5] = (Q)&pb;
    fire(9, 2, fill);
  }
  api(6, 514, 1, args);
  api(7, 311, 1, args);
}
static void *slot_stress_worker(void *arg) {
  (void)arg;
  Handle pb = STREAM;
  for (U i = 0; i < 200; ++i) {
    Q k[9] = {[1] = 8, [2] = 9, [3] = 0xdeadbeefULL, [4] = (Q)FUNC,
              [5] = 1ULL|(1ULL<<32), [6] = 32ULL|(1ULL<<32), [7] = 1ULL|(1ULL<<32)};
    fire(3, 1, k);
    k[6] = (Q)&pb;
    fire(3, 4, k);
    fire(3, 5, k);
  }
  return NULL;
}
static void *sync_stress_worker(void *arg) {
  U kind = *(U *)arg;
  for (U i = 0; i < 60; ++i) {
    assert(!cuptiActivityEnable(kind));
    assert(!cuptiActivityDisable(kind));
  }
  assert(!cuptiActivityEnable(kind));
  return NULL;
}
int main(void) {
  assert(!cuptiActivityRegisterCallbacks(request, done));
  assert(!cuptiActivityEnable(38) && !cuptiActivityEnable(36));
  sync_test();
  assert(!cuptiActivityEnable(5) && !cuptiActivityEnable(10) && !cuptiActivityEnable(2));
  const U ids[] = {10,11,138,200,251,317,318,336};
  for (U i = 0; i < 624; ++i) call(7, ids[i % 8], NULL);
  const U versions[] = {3,4,260,5};
  for (U i = 0; i < 40; ++i) replay(versions[i % 4]);
  assert(!cuptiActivityFlushAll(1));
  check_driver();
  assert(counts[10] == 5240 && counts[2] == 480 && counts[5] == 664);
  for (U i = 0; i < 8; ++i) assert(runtime[ids[i]] == 78);
  size_t drops;
  assert(!cuptiActivityGetNumDroppedRecords(NULL, 0, &drops) && !drops);
  // Copy nodes still come from the copy engine during QMD replay.
  assert(!cuptiActivityEnable(1));
  Q args[] = {1018, 9};
  Handle pb = STREAM;
  Q copy[] = {0, 8, 9, 4096, 1, (Q)&pb};
  api(6, 514, 0, args);
  fire(8, 1, copy);
  fire(8, 2, copy);
  copy[4] = (Q)&pb;
  fire(8, 3, copy);
  api(6, 514, 1, args);
  assert(!cuptiActivityFlushAll(1) && atomic_load(&counts[1]) == 1);

  // Issue #33.5a: Externally armed QMD Release-0 must NOT be overwritten.
  {
    Handle pb = STREAM;
    U ext_qmd[64] = {0};
    ext_qmd[42] = 0x1000;
    ext_qmd[32] = 0x11112222; // prog_lo (v5 off=0x80)
    ext_qmd[33] = 0x00000001; // prog_hi
    ext_qmd[24] = 0xdead0000; // rel_lo (v5 off=0x60) -> external VA outside ring!
    ext_qmd[25] = 0x00000009; // rel_hi
    ext_qmd[9]  = 0x00010000; // ctrl (v5 off=0x24): RELEASE0_ENABLE armed!
    U before_k = atomic_load(&counts[10]);
    Q node[] = {0, 8, 9, (Q)FUNC, (Q)ext_qmd, 0x90000, 5, (Q)&pb, 9};
    fire(11, 3, node);
    assert(!cuptiActivityFlushAll(1));
    assert(atomic_load(&counts[10]) == before_k);
    assert(ext_qmd[24] == 0xdead0000 && ext_qmd[25] == 0x00000009);
    assert(ext_qmd[32] == 0x11112222 && ext_qmd[33] == 0x00000001);
  }

  // Issue #33.5b: Patched QMD must disarm & restore original words on unprofiled replay.
  {
    Handle pb = STREAM;
    U live_qmd[64] = {0};
    live_qmd[42] = 0x1000;
    live_qmd[32] = 0x33334440; // orig prog_lo (v5 off=0x80)
    live_qmd[33] = 0x00000002; // orig prog_hi
    live_qmd[24] = 0x00000000; // orig rel_lo (unarmed)
    live_qmd[25] = 0x00000000; // orig rel_hi
    live_qmd[9]  = 0x00000000; // orig ctrl
    Q node[] = {0, 8, 9, (Q)FUNC, (Q)live_qmd, 0x90400, 5, (Q)&pb, 9};
    fire(11, 3, node);
    assert(live_qmd[32] != 0x33334440); // Patched to trampoline!
    assert((live_qmd[9] & 0x00010000u) != 0); // Release-0 armed!
    assert(!cuptiActivityDisable(10));
    assert(cb_is_enabled(11, 3)); // Kept armed in disarm-only mode!
    U w_before = qmd_write_count();
    fire(11, 3, node); // Unprofiled replay -> disarms QMD!
    assert(qmd_write_count() > w_before);
    assert(live_qmd[32] == 0x33334440 && live_qmd[33] == 0x00000002);
    assert(live_qmd[24] == 0 && live_qmd[25] == 0 && live_qmd[9] == 0);
    assert(!cuptiActivityEnable(10));
  }

  // Graph memset DOM=9 CBID=1 exact w[6]=bytes, w[7]=value decoding.
  {
    Handle pb = STREAM;
    Q args[] = {1018, 9};
    Q fill[10] = {[1] = 8, [2] = 9, [5] = (4ULL << 32), [6] = 352, [7] = 0xdeadbeefULL, [9] = (Q)&pb};
    api(6, 514, 0, args);
    fire(9, 1, fill);
    fill[5] = (Q)&pb;
    fire(9, 2, fill);
    api(6, 514, 1, args);
    assert(!cuptiActivityFlushAll(1));
    assert(atomic_load(&last_memset_bytes) == 352 && atomic_load(&last_memset_val) == 0xdeadbeefu);
  }

  // Issue #33.3: Per-stream capture exclusion: capturing on stream 19 must not drop stream 9.
  {
    Handle pb = STREAM;
    Q cap_args[] = {19, 0};
    api(7, 315, 0, cap_args);
    api(7, 315, 1, cap_args);
    U before_k = atomic_load(&counts[10]);
    Q k_cap[9] = {[1] = 8, [2] = 19, [3] = 0xdeadbeefULL, [4] = (Q)FUNC, [5] = 1ULL|(1ULL<<32), [6] = 32ULL|(1ULL<<32), [7] = 1ULL|(1ULL<<32)};
    fire(3, 1, k_cap); k_cap[6] = (Q)&pb; fire(3, 4, k_cap); fire(3, 5, k_cap);
    assert(!cuptiActivityFlushAll(1));
    assert(atomic_load(&counts[10]) == before_k); // Capturing stream skipped!
    Q k_sib[9] = {[1] = 8, [2] = 9, [3] = 0xdeadbeefULL, [4] = (Q)FUNC, [5] = 1ULL|(1ULL<<32), [6] = 32ULL|(1ULL<<32), [7] = 1ULL|(1ULL<<32)};
    fire(3, 1, k_sib); k_sib[6] = (Q)&pb; fire(3, 4, k_sib); fire(3, 5, k_sib);
    assert(!cuptiActivityFlushAll(1));
    assert(atomic_load(&counts[10]) == before_k + 1); // Sibling stream recorded!
    api(7, 319, 0, cap_args);
    api(7, 319, 1, cap_args);
  }

  // Issue #33.1 & #33.2: Concurrent multi-thread etbl_reserve_slot + etbl_sync_domains stress.
  {
    U before_k = atomic_load(&counts[10]);
    pthread_t kth[8];
    for (U i = 0; i < 8; ++i) assert(!pthread_create(&kth[i], NULL, slot_stress_worker, NULL));
    for (U i = 0; i < 8; ++i) assert(!pthread_join(kth[i], NULL));
    assert(!cuptiActivityFlushAll(1));
    assert(atomic_load(&counts[10]) == before_k + 1600);

    pthread_t sth[2];
    U kinds_toggle[2] = {1, 2};
    for (U i = 0; i < 2; ++i) assert(!pthread_create(&sth[i], NULL, sync_stress_worker, &kinds_toggle[i]));
    for (U i = 0; i < 2; ++i) assert(!pthread_join(sth[i], NULL));
    assert(cb_is_enabled(8, 1) && cb_is_enabled(9, 1));
  }

  // Issue #34: Hopper CUDA 13.0 multi-dim launch via public ABI + calibrated DOM=3 fallback,
  // verifying w[8]=234916 (monotonic launch ID) never corrupts dynamicSharedMemory.
  {
    Handle pb = STREAM;
    Q lp[8] = {
      (Q)FUNC,
      4ULL | (1ULL << 32),    // grid=(4, 1, 1)
      1ULL | (64ULL << 32),   // gz=1, bx=64
      8ULL | (1ULL << 32),    // by=8, bz=1
      2064ULL,                // dynamicSharedMemory=2064
      9ULL,                   // stream
      0, 0
    };
    Q k13[9] = {
      [1] = 8, [2] = 9, [3] = 0xdeadbeefULL, [4] = (Q)FUNC,
      [5] = 4ULL | (1ULL << 32),    // gx=4, gy=1
      [6] = 64ULL | (8ULL << 32),   // bx=64, by=8
      [7] = 1ULL | (1ULL << 32),    // bz=1, gz=1
      [8] = 234916ULL               // monotonic launch counter (MUST NOT become smem!)
    };
    api(6, 307, 0, lp);
    fire(3, 1, k13);
    k13[6] = (Q)&pb;
    fire(3, 4, k13);
    fire(3, 5, k13);
    api(6, 307, 1, lp);
    assert(!cuptiActivityFlushAll(1));
    assert(atomic_load(&last_k_gx) == 4 && atomic_load(&last_k_gy) == 1 && atomic_load(&last_k_gz) == 1);
    assert(atomic_load(&last_k_bx) == 64 && atomic_load(&last_k_by) == 8 && atomic_load(&last_k_bz) == 1);
    assert(atomic_load(&last_k_smem) == 2064);

    // Direct DOM=3 without public API callback: calibrated layout decodes (13,1,1)/(512,1,1) & smem=0.
    Q k13_direct[9] = {
      [1] = 8, [2] = 9, [3] = 0xdeadbeefULL, [4] = (Q)FUNC,
      [5] = 13ULL | (1ULL << 32),
      [6] = 512ULL | (1ULL << 32),
      [7] = 1ULL | (1ULL << 32),
      [8] = 234929ULL
    };
    fire(3, 1, k13_direct);
    k13_direct[6] = (Q)&pb;
    fire(3, 4, k13_direct);
    fire(3, 5, k13_direct);
    assert(!cuptiActivityFlushAll(1));
    assert(atomic_load(&last_k_gx) == 13 && atomic_load(&last_k_gy) == 1 && atomic_load(&last_k_gz) == 1);
    assert(atomic_load(&last_k_bx) == 512 && atomic_load(&last_k_by) == 1 && atomic_load(&last_k_bz) == 1);
    assert(atomic_load(&last_k_smem) == 0);
  }

  // Issue #35: Static CBID name fallback resolves all CUDA 12/13 Driver & Runtime CBIDs deterministically.
  {
    const char *nm = NULL;
    assert(!cuptiGetCallbackName(1, 16, &nm) && !strcmp(nm, "cuCtxGetDevice"));
    assert(!cuptiGetCallbackName(1, 19, &nm) && !strcmp(nm, "cuModuleLoadData"));
    assert(!cuptiGetCallbackName(1, 86, &nm) && !strcmp(nm, "cuFuncSetCacheConfig"));
    assert(!cuptiGetCallbackName(1, 481, &nm) && !strcmp(nm, "cuFuncSetAttribute"));
    assert(!cuptiGetCallbackName(1, 553, &nm) && !strcmp(nm, "cuMemSetAccess"));
    assert(!cuptiGetCallbackName(2, 27, &nm) && !strcmp(nm, "cudaHostAlloc_v3020"));
    assert(cuptiGetCallbackName(1, 0, &nm) != 0);
    assert(cuptiGetCallbackName(2, 0, &nm) != 0);
  }

  // Issue #33.4: Context retire reclaims pinned host ring memory (zero leak).
  {
    Q destroy_args[] = {8};
    U allocs_before = ring_alloc_count();
    U frees_before = ring_free_count();
    assert(allocs_before >= 1);
    call(6, 11, destroy_args); // cuCtxDestroy_v2(ctx=8)
    assert(ring_free_count() == frees_before + 1);
  }

  assert(!cuptiFinalize());
  puts("Mock QMD v3/v4/v5: kernel=5240 memset=480 rt=664 WFI=0 drops=0, sync=14 events=8");
}
#endif
