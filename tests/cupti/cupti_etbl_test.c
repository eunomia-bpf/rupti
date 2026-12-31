#define _GNU_SOURCE
// Exercise export-table registration and replay without a CUDA installation.
#include "cupti_test.h"
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <time.h>
#include <sys/mman.h>
#include <unistd.h>

typedef void (*Callback)(void *, U, U, const void *);
#ifdef ETBL_DRIVER
static Callback callback;
static _Atomic unsigned char enabled[25][1024];
static _Atomic U waits, queries, pins, ring_allocs, ring_frees, qmd_gpu_writes, all_disables, ts_releases;
#define GPU_BASE UINT64_C(0x2150000000)
static U sm(void) { return getenv("RUPTI_TEST_SM") ? atoi(getenv("RUPTI_TEST_SM")) : 120; }
static _Alignas(32) unsigned char ring[65536 * 32];

int cuCtxGetCurrent(Handle *out) { *out = (Handle)8; return 0; }
int cuCtxGetDevice(int *out) { *out = 0; return 0; }
int cuDeviceGetAttribute(int *out, int attr, int dev) {
  assert(!dev);
  switch (attr) {
  case 75: *out = sm() / 10; return 0;
  case 76: *out = sm() % 10; return 0;
  case 8: *out = 49152; return 0;
  case 16: *out = 132; return 0;
  case 39: *out = 2048; return 0;
  case 97: *out = (sm() == 90 || sm() == 100 || sm() == 103) ? 232448 : 101376; return 0;
  default: return 1;
  }
}
int cuCtxGetLimit(size_t *out, int limit) {
  if (limit != 0) return 1;
  *out = 1024;
  return 0;
}
int cuCtxGetSharedMemConfig(int *out) { *out = 2; return 0; }
int cuPointerGetAttribute(void *out, int attr, Q ptr) {
  if (attr == 8) { *(unsigned *)out = (ptr == 0x4000ULL) ? 1u : 0u; return 0; }
  if (attr == 2) {
    if (ptr == 0x2000ULL) { *(unsigned *)out = 1u; return 0; }
    if (ptr == 0x3000ULL) { *(unsigned *)out = 2u; return 0; }
    if (ptr == 0x4000ULL) { *(unsigned *)out = 4u; return 0; }
    return 1; // unregistered pageable host pointer
  }
  return 1;
}
int cuStreamGetPriority(Handle s, int *out) {
  *out = (s == (Handle)0x7777ULL) ? -3 : 0;
  return 0;
}
int cuOccupancyMaxPotentialClusterSize(int *out, Handle f, const void *cfg) {
  (void)cfg;
  if (f != (Handle)45) return 1;
  *out = 8;
  return 0;
}
int cuOccupancyMaxActiveClusters(int *out, Handle f, const void *cfg) {
  (void)cfg;
  if (f != (Handle)45) return 1;
  *out = 4;
  return 0;
}
int cuFuncGetName(const char **out, Handle f) {
  if (f == (Handle)44) { *out = "updated"; return 0; }
  if (f == (Handle)45) { *out = "hopper_smem"; return 0; }
  if (f != FUNC) return 1;
  *out = "graph_kernel";
  return 0;
}
int cuFuncGetAttribute(int *out, int attr, Handle f) {
  if (f == (Handle)45) {
    if (attr == 1) { *out = 0; return 0; }
    if (attr == 4) { *out = 64; return 0; }
    if (attr == 8) { *out = 98304; return 0; }
    if (attr == 9) { *out = 100; return 0; }
    return 1;
  }
  assert(f == FUNC || f == (Handle)44);
  if (attr == 8) { *out = 49152; return 0; }
  if (attr != 1) return 1;
  ++queries;
  *out = 2048;
  return 0;
}
static _Atomic U cap_query_mask;
int cuStreamIsCapturing(Handle stream, int *state) {
  uintptr_t s = (uintptr_t)stream;
  if (s >= 21 && s <= 27) atomic_fetch_or(&cap_query_mask, 1u << (s - 21));
  *state = (s == 19 || (s >= 21 && s <= 27)) ? 1 : 0;
  return 0;
}
int cuMemHostAlloc(Handle *out, size_t bytes, U flags) {
  if (bytes == 2048) { atomic_fetch_add(&pins, 1); *out = calloc(1, bytes); return !*out; }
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
U all_disable_count(void) { return atomic_load(&all_disables); }
U ts_release_count(void) { return atomic_load(&ts_releases); }
U cap_query_mask_get(void) { return atomic_load(&cap_query_mask); }
void cap_query_mask_reset(void) { atomic_store(&cap_query_mask, 0); }
U wait_idle_count(void) { return atomic_load(&waits); }
static int subscribe(U *h, Callback cb, void *data) {
  assert(!data);
  callback = cb;
  *h = 1;
  return 0;
}
static int unsubscribe(U h) {
  assert(h == 1 && callback);
  callback = NULL;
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
  if (!on) atomic_fetch_add(&all_disables, 1);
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
  atomic_fetch_add(&ts_releases, 1);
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
static void drv_fire(U dom, U id, const void *data) {
  if (callback && atomic_load(&enabled[dom][id])) callback(NULL, dom, id, data);
}
static void drv_api(U dom, U id, U site, const void *params) {
  int rc = 0;
  Q data[15] = {[0] = sizeof data, [5] = (Q)&rc, [7] = (Q)params,
                [8] = 8, [10] = id | ((Q)site << 32)};
  drv_fire(dom, id, data);
}
static void drv_call(U dom, U id, const void *params) {
  drv_api(dom, id, 0, params);
  drv_api(dom, id, 1, params);
}
int cudaMemcpyAsync(void *dst, const void *src, size_t bytes, uint32_t kind, void *stream) {
  Handle pb = stream ? (Handle)stream : (Handle)9;
  Q args[5] = {(Q)(uintptr_t)dst, (Q)(uintptr_t)src, (Q)bytes, (Q)kind, (Q)(uintptr_t)stream};
  Q w[7] = {[1] = 8, [2] = (Q)(uintptr_t)stream, [3] = (Q)bytes, [4] = (Q)kind, [5] = (Q)&pb};
  drv_api(7, 41, 0, args);
  drv_fire(8, 1, w);
  drv_fire(8, 2, w);
  w[4] = (Q)&pb;
  drv_fire(8, 3, w);
  drv_api(7, 41, 1, args);
  return 0;
}
int cudaMemsetAsync(void *dst, int val, size_t bytes, void *stream) {
  Handle pb = stream ? (Handle)stream : (Handle)9;
  Q args[4] = {(Q)(uintptr_t)dst, (Q)(uint32_t)val, (Q)bytes, (Q)(uintptr_t)stream};
  Q w[10] = {[1] = 8, [2] = (Q)(uintptr_t)stream,
             [5] = 1ULL | ((Q)(uint8_t)val << 32), [6] = (Q)bytes, [7] = 1, [9] = (Q)&pb};
  drv_api(7, 51, 0, args);
  drv_fire(9, 3, w);
  w[5] = (Q)&pb;
  drv_fire(9, 1, w);
  drv_fire(9, 2, w);
  drv_api(7, 51, 1, args);
  return 0;
}
int cuMemCreate(uint64_t *out, size_t bytes, const void *props, uint64_t flags) {
  if (out) *out = 0x71000ULL;
  Q args[4] = {(Q)(uintptr_t)out, (Q)bytes, (Q)(uintptr_t)props, (Q)flags};
  drv_call(6, 549, args);
  return 0;
}
int cuMemRelease(uint64_t handle) {
  Q args[1] = {handle};
  drv_call(6, 550, args);
  return 0;
}
int cuMemMap(uint64_t addr, size_t bytes, size_t offset, uint64_t handle, uint64_t flags) {
  Q args[5] = {addr, (Q)bytes, (Q)offset, handle, flags};
  drv_call(6, 551, args);
  return 0;
}
int cuMemUnmap(uint64_t addr, size_t bytes) {
  Q args[2] = {addr, (Q)bytes};
  drv_call(6, 552, args);
  return 0;
}
int cuGetExportTable(const void **out, const uint8_t *uuid) {
  static void *tc[] = {(Handle)80, [3] = subscribe, unsubscribe, [6] = enable, domain, all, feature};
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
U all_disable_count(void);
U ts_release_count(void);
U cap_query_mask_get(void);
void cap_query_mask_reset(void);
U wait_idle_count(void);
int cudaMemcpyAsync(void *, const void *, size_t, uint32_t, void *);
int cudaMemsetAsync(void *, int, size_t, void *);
int cuMemCreate(uint64_t *, size_t, const void *, uint64_t);
int cuMemRelease(uint64_t);
int cuMemMap(uint64_t, size_t, size_t, uint64_t, uint64_t);
int cuMemUnmap(uint64_t, size_t);
static _Atomic U counts[64], sync_types[5], runtime[1024], driver_cb[1024];
static _Atomic U marker_flags[8], mem2_ops[4], stream_ev_count, last_stream_flag, last_stream_prio;
static _Atomic U small_buf_mode, nvtx_order_check, nvtx_oob_inversions, nvtx_checked_starts, nvtx_checked_ends;
static _Atomic unsigned char nvtx_seen_start[131072];
typedef struct { U op, mkind; Q addr, bytes; } Mem2Rec;
static _Atomic U mem2_log_on, mem2_log_n;
static Mem2Rec mem2_log[32];
static _Atomic Q last_memset_bytes;
static _Atomic U last_memset_val;
static _Atomic U last_k_gx, last_k_gy, last_k_gz, last_k_bx, last_k_by, last_k_bz, last_k_smem;
typedef struct {
  U kind, stream, a, b, c, d, e, f, g, h;
  int prio;
  Q lmem;
} I55Rec;
static _Atomic U i55_log_on, i55_log_n;
static I55Rec i55_log[32];
static void request(uint8_t **out, size_t *size, size_t *limit) {
  *limit = 0;
  *size = atomic_load(&small_buf_mode) ? 512 : 65536;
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
    if (atomic_load(&i55_log_on)) {
      U idx = atomic_fetch_add(&i55_log_n, 1);
      if (idx < 32) {
        I55Rec r = {.kind = kind};
        if (kind == 10 || kind == 3) {
          r.stream = word(p, 48);
          r.a = (word(p, 4) >> 8) & 0xffu;         // sharedMemoryConfig
          r.b = word(p, 140);                      // sharedMemoryExecuted
          r.c = (word(p, 136) >> 8) & 0xffu;       // isSharedMemoryCarveoutRequested
          r.d = (word(p, 136) >> 16) & 0xffu;      // sharedMemoryCarveoutRequested
          r.e = word(p, 172);                      // channelType
          r.h = word(p, 152);                      // shmemLimitConfig
          r.f = word(p, 200);                      // maxPotentialClusterSize
          r.g = word(p, 204);                      // maxActiveClusters
          memcpy(&r.lmem, (const char *)p + 192, sizeof r.lmem);
          U ver = 0;
          if (!cuptiGetVersion(&ver) && ver >= 130000) {
            memcpy(&r.prio, (const char *)p + 216, sizeof r.prio);
          }
        } else if (kind == 1) {
          r.stream = word(p, 40);
          r.a = word(p, 4) & 0xffu;                // copyKind
          r.b = (word(p, 4) >> 8) & 0xffu;         // srcKind
          r.c = (word(p, 4) >> 16) & 0xffu;        // dstKind
          r.e = word(p, 80);                       // channelType
        } else if (kind == 2) {
          r.stream = word(p, 40);
          r.e = word(p, 80);                       // channelType
        } else if (kind == 38) {
          r.stream = word(p, 32);
          r.a = word(p, 4);                        // sync type
        }
        i55_log[idx] = r;
      }
      continue;
    }
    assert(!cuptiGetStreamId(NULL, STREAM, &stream));
    assert(!cuptiGetGraphId((Handle)77, &event));
    assert(kind < 64);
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
      U stream19 = 0;
      assert(!cuptiGetStreamId(NULL, (Handle)19, &stream19));
      assert(type && type <= 4);
      U s = word(p, 32);
      assert(type == 1 || type == 4 ? s == UINT32_MAX : (s == stream || s == stream19));
      assert(word(p, 36) == (type <= 2 ? event : UINT32_MAX));
      ++sync_types[type];
    } else if (kind == 4) {
      assert(word(p, 4) < 1024);
      ++driver_cb[word(p, 4)];
    } else if (kind == 5) {
      assert(word(p, 4) < 1024);
      ++runtime[word(p, 4)];
    } else if (kind == 12) {
      U fl = word(p, 4);
      assert(fl < 8);
      atomic_fetch_add(&marker_flags[fl], 1);
      if (atomic_load(&nvtx_order_check)) {
        U mid = word(p, 16) & 131071u;
        if (fl == 2) {
          atomic_store_explicit(&nvtx_seen_start[mid], 1, memory_order_release);
          atomic_fetch_add(&nvtx_checked_starts, 1);
        } else if (fl == 4) {
          if (!atomic_load_explicit(&nvtx_seen_start[mid], memory_order_acquire)) {
            atomic_fetch_add(&nvtx_oob_inversions, 1);
          }
          atomic_fetch_add(&nvtx_checked_ends, 1);
        }
      }
    } else if (kind == 36) {
      assert(word(p, 16) == event && word(p, 12) == stream);
    } else if (kind == 37) {
      atomic_fetch_add(&stream_ev_count, 1);
      if (word(p, 16) != 0) {
        atomic_store(&last_stream_flag, word(p, 16));
        atomic_store(&last_stream_prio, word(p, 12));
      }
    } else if (kind == 49) {
      U op = word(p, 4);
      if (op < 4) atomic_fetch_add(&mem2_ops[op], 1);
      if (atomic_load(&mem2_log_on)) {
        U idx = atomic_fetch_add(&mem2_log_n, 1);
        if (idx < 32) {
          Q addr = 0, bytes = 0;
          memcpy(&addr, (const char *)p + 16, sizeof addr);
          memcpy(&bytes, (const char *)p + 24, sizeof bytes);
          mem2_log[idx] = (Mem2Rec){.op = op, .mkind = word(p, 8), .addr = addr, .bytes = bytes};
        }
      }
    } else if (kind == 1) {
      assert(word(p, 8) == 4096);
    } else if (kind == 2) {
      Q b = 0;
      memcpy(&b, (const char *)p + 8, 8);
      atomic_store(&last_memset_bytes, b);
      atomic_store(&last_memset_val, word(p, 4));
    }
    atomic_fetch_add(&counts[kind], 1);
  }
  if (atomic_load(&small_buf_mode)) sched_yield();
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

static void *nvtx_order_worker(void *arg) {
  int id = (int)(intptr_t)arg;
  for (int i = 0; i < 400; ++i) {
    nvtxRangePushA("order_push");
    if ((i & 3) == 0) sched_yield();
    nvtxRangePop();
    uint64_t r = nvtxRangeStartA("order_start");
    if ((i & 3) == 1) sched_yield();
    nvtxRangeEnd(r);
  }
  (void)id;
  return NULL;
}

static void *noise_api_worker(void *arg) {
  (void)arg;
  for (int i = 0; i < 600; ++i) {
    Q a[2] = {0x9000ULL + (Q)i, 64};
    call(6, 551, a);
    call(6, 552, a);
  }
  return NULL;
}

static void *retire_ctx_thread(void *arg) {
  Q destroy_args[] = {(Q)(uintptr_t)arg};
  call(6, 11, destroy_args);
  return NULL;
}

int main(void) {
  assert(!cuptiActivityRegisterCallbacks(request, done));
  assert(!cuptiActivityEnable(38) && !cuptiActivityEnable(36));
  sync_test();
  assert(!cuptiActivityEnable(5) && !cuptiActivityEnable(10) && !cuptiActivityEnable(2));
  const U ids[] = {10,11,138,200,251,317,318,336};
  Q query_event = 77;
  for (U i = 0; i < 624; ++i) {
    U id = ids[i % 8];
    call(7, id, id == 138 ? &query_event : NULL);
  }
  const U versions[] = {3,4,260,5};
  for (U i = 0; i < 40; ++i) replay(versions[i % 4]);
  assert(!cuptiActivityFlushAll(1));
  check_driver();
  assert(counts[10] == 5240 && counts[2] == 480 && counts[5] == 664);
  assert(counts[38] == 14 + 78 && sync_types[1] == 2 + 78);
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

  // Issue #41.1: Live etbl_sync_domains transitions must NEVER call en_all(0).
  assert(all_disable_count() == 0);

  // Issue #41.3: CUDA 13 __cudaLaunchKernel (domain 7, cbid 505/506) captures dims & dynamic smem.
  {
    Handle pb = STREAM;
    Q rt505[8] = {
      (Q)FUNC,
      9ULL | (3ULL << 32),      // grid=(9, 3, 2)
      2ULL | (128ULL << 32),    // gz=2, bx=128
      4ULL | (2ULL << 32),      // by=4, bz=2
      0,                        // args
      4096ULL,                  // dynamicSharedMemory=4096
      9ULL,                     // stream
      0
    };
    Q k13_505[9] = {
      [1] = 8, [2] = 9, [3] = 0xdeadbeefULL, [4] = (Q)FUNC,
      [5] = 9ULL | (3ULL << 32), [6] = 128ULL | (4ULL << 32), [7] = 2ULL | (2ULL << 32),
      [8] = 999999ULL
    };
    assert(cb_is_enabled(7, 505) && cb_is_enabled(7, 506));
    api(7, 505, 0, rt505);
    fire(3, 1, k13_505);
    k13_505[6] = (Q)&pb;
    fire(3, 4, k13_505);
    fire(3, 5, k13_505);
    api(7, 505, 1, rt505);
    assert(!cuptiActivityFlushAll(1));
    assert(atomic_load(&last_k_gx) == 9 && atomic_load(&last_k_gy) == 3 && atomic_load(&last_k_gz) == 2);
    assert(atomic_load(&last_k_bx) == 128 && atomic_load(&last_k_by) == 4 && atomic_load(&last_k_bz) == 2);
    assert(atomic_load(&last_k_smem) == 4096);
  }

  // Issue #42: Enabling MEMORY2(49) + STREAM(37) + MEMCPY(1) + MEMSET(2) + DRIVER(4) + RUNTIME(5)
  // simultaneously via ETBL emits async memcpy/memset GPU activities, cuMemCreate/Map/Unmap/Release,
  // and stream create/destroy with exact flags & priority.
  {
    assert(!cuptiActivityEnable(4));
    assert(!cuptiActivityEnable(37));
    assert(!cuptiActivityEnable(49));
    assert(all_disable_count() == 0);
    Handle pb = STREAM;
    U mc_before = atomic_load(&counts[1]);
    U ms_before = atomic_load(&counts[2]);
    U m2_alloc_before = atomic_load(&mem2_ops[1]);
    U m2_free_before = atomic_load(&mem2_ops[2]);
    U st_before = atomic_load(&stream_ev_count);
    Q mc_args[5] = {0x1000, 0x2000, 4096, 1, 9};
    Q mc_w[7] = {[1] = 8, [2] = 9, [3] = 4096, [4] = 1, [5] = (Q)&pb};
    api(7, 41, 0, mc_args);
    fire(8, 1, mc_w);
    fire(8, 2, mc_w);
    mc_w[4] = (Q)&pb;
    fire(8, 3, mc_w);
    api(7, 41, 1, mc_args);
    Q ms_args[4] = {0x3000, 0x5a, 256, 9};
    Q ms_w[10] = {[1] = 8, [2] = 9, [5] = 1ULL | (0x5aULL << 32), [6] = 256, [7] = 1, [9] = (Q)&pb};
    api(7, 51, 0, ms_args);
    fire(9, 3, ms_w);
    ms_w[5] = (Q)&pb;
    fire(9, 1, ms_w);
    fire(9, 2, ms_w);
    api(7, 51, 1, ms_args);
    Q mem_handle = 0x70000;
    Q create_a[4] = {(Q)&mem_handle, 65536, 0, 0};
    call(6, 549, create_a);
    Q map_a[5] = {0x80000000ULL, 65536, 0, mem_handle, 0};
    call(6, 551, map_a);
    Q unmap_a[2] = {0x80000000ULL, 65536};
    call(6, 552, unmap_a);
    Q rel_a[1] = {mem_handle};
    call(6, 550, rel_a);
    Handle new_s = (Handle)0x5555;
    Q sc_a[2] = {(Q)&new_s, 1ULL | ((Q)(uint32_t)(-2) << 32)};
    call(7, 202, sc_a);
    Q sd_a[1] = {(Q)new_s};
    call(7, 201, sd_a);
    assert(!cuptiActivityFlushAll(1));
    assert(atomic_load(&counts[1]) == mc_before + 1);
    assert(atomic_load(&counts[2]) == ms_before + 1);
    assert(atomic_load(&runtime[41]) >= 1 && atomic_load(&runtime[51]) >= 1);
    assert(atomic_load(&driver_cb[549]) >= 1 && atomic_load(&driver_cb[551]) >= 1);
    assert(atomic_load(&mem2_ops[1]) >= m2_alloc_before + 2);
    assert(atomic_load(&mem2_ops[2]) >= m2_free_before + 2);
    assert(atomic_load(&stream_ev_count) >= st_before + 2);
    assert(atomic_load(&last_stream_flag) == 2 && atomic_load(&last_stream_prio) == (uint32_t)(-2));
    // Invoke real LD_PRELOAD-interposed symbols directly to verify zero re-entrancy suppression.
    {
      U mc2 = atomic_load(&counts[1]), ms2 = atomic_load(&counts[2]);
      U rt41 = atomic_load(&runtime[41]), rt51 = atomic_load(&runtime[51]);
      U dr549 = atomic_load(&driver_cb[549]), dr551 = atomic_load(&driver_cb[551]);
      U m2a = atomic_load(&mem2_ops[1]), m2f = atomic_load(&mem2_ops[2]);
      uint64_t h2 = 0;
      assert(!cudaMemcpyAsync((void *)0x1000, (const void *)0x2000, 4096, 1, STREAM));
      assert(!cudaMemsetAsync((void *)0x3000, 0x5a, 256, STREAM));
      assert(!cuMemCreate(&h2, 65536, NULL, 0) && h2 == 0x71000ULL);
      assert(!cuMemMap(0x81000000ULL, 65536, 0, h2, 0));
      assert(!cuMemUnmap(0x81000000ULL, 65536));
      assert(!cuMemRelease(h2));
      assert(!cuptiActivityFlushAll(1));
      assert(atomic_load(&counts[1]) == mc2 + 1);
      assert(atomic_load(&counts[2]) == ms2 + 1);
      assert(atomic_load(&runtime[41]) == rt41 + 1 && atomic_load(&runtime[51]) == rt51 + 1);
      assert(atomic_load(&driver_cb[549]) == dr549 + 1 && atomic_load(&driver_cb[551]) == dr551 + 1);
      assert(atomic_load(&mem2_ops[1]) >= m2a + 2 && atomic_load(&mem2_ops[2]) >= m2f + 2);
    }
    assert(!cuptiActivityDisable(49));
    assert(!cuptiActivityDisable(37));
    assert(!cuptiActivityDisable(4));
  }

  // Issue #41.2 & #44.2: Forked multi-stream capture (stream 19) suppresses pushbuffer writes,
  // and failed cuStreamEndCapture (rc=1) keeps stream 18 in cap_streams until real end (rc=0).
  {
    Handle pb = STREAM;
    Q beg18[2] = {18, 0};
    call(6, 539, beg18);
    Q wait19[3] = {19, 77, 0};
    call(6, 295, wait19);
    U rel_before = ts_release_count();
    U wfi_before = wait_idle_count();
    Q mc19[5] = {0x1000, 0x2000, 4096, 1, 19};
    Q mcw19[7] = {[1] = 8, [2] = 19, [3] = 4096, [4] = 1, [5] = (Q)&pb};
    api(7, 41, 0, mc19);
    fire(8, 1, mcw19);
    fire(8, 2, mcw19);
    mcw19[4] = (Q)&pb;
    fire(8, 3, mcw19);
    api(7, 41, 1, mc19);
    Q k19[9] = {[1] = 8, [2] = 19, [4] = (Q)FUNC, [6] = (Q)&pb};
    fire(3, 4, k19);
    fire(3, 5, k19);
    assert(ts_release_count() == rel_before && wait_idle_count() == wfi_before);

    Q g_out = 0;
    Q end18[2] = {18, (Q)&g_out};
    int fail_rc = 1;
    Q fail_data[15] = {[0] = sizeof fail_data, [5] = (Q)&fail_rc, [7] = (Q)end18,
                       [8] = 8, [10] = 497 | (1ULL << 32)};
    api(6, 497, 0, end18);
    fire(6, 497, fail_data);
    Q k18[9] = {[1] = 8, [2] = 18, [4] = (Q)FUNC, [6] = (Q)&pb};
    fire(3, 4, k18);
    fire(3, 5, k18);
    assert(ts_release_count() == rel_before && wait_idle_count() == wfi_before);
    call(6, 497, end18);
    assert(all_disable_count() == 0);
  }

  // Issue #43 & #41.4: NVTX NULL-text Push/Start emits START(2)+END(4), disable(12) clears
  // open phase state (0 orphan ENDs), and 100,000 Start/End pairs stay O(1) with zero tombstones.
  {
    assert(!cuptiActivityEnable(12));
    U st0 = atomic_load(&marker_flags[2]), en0 = atomic_load(&marker_flags[4]);
    nvtxRangePushA(NULL);
    nvtxRangePop();
    uint64_t rid = nvtxRangeStartA(NULL);
    nvtxRangeEnd(rid);
    assert(!cuptiActivityFlushAll(1));
    assert(atomic_load(&marker_flags[2]) == st0 + 2);
    assert(atomic_load(&marker_flags[4]) == en0 + 2);

    nvtxRangePushA("phase1_push");
    uint64_t leaked = nvtxRangeStartA("phase1_start");
    assert(!cuptiActivityDisable(12));
    assert(!cuptiActivityFlushAll(1));
    U en_before_re = atomic_load(&marker_flags[4]);
    assert(!cuptiActivityEnable(12));
    nvtxRangePop();
    nvtxRangeEnd(leaked);
    assert(!cuptiActivityFlushAll(1));
    assert(atomic_load(&marker_flags[4]) == en_before_re);

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    for (uint64_t i = 0; i < 100000; ++i) {
      uint64_t id = nvtxRangeStartA("stress");
      nvtxRangeEnd(id);
      if ((i & 4095) == 4095) assert(!cuptiActivityFlushAll(1));
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double ms = (double)(t1.tv_sec - t0.tv_sec) * 1e3 + (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;
    assert(ms < 5000.0);
    assert(!cuptiActivityFlushAll(1));
    U en_before_orphan = atomic_load(&marker_flags[4]);
    nvtxRangeEnd(0xdeadbeefULL);
    assert(!cuptiActivityFlushAll(1));
    assert(atomic_load(&marker_flags[4]) == en_before_orphan);
    assert(!cuptiActivityDisable(12));
  }

  // Issue #33.4: Clean context retire reclaims pinned host ring memory (zero leak, zero drops).
  {
    assert(all_disable_count() == 0);
    Q destroy_args[] = {8};
    U allocs_before = ring_alloc_count();
    U frees_before = ring_free_count();
    assert(allocs_before >= 1);
    call(6, 11, destroy_args);
    assert(ring_free_count() == frees_before + 1);
  }

  assert(!cuptiFinalize());

  // Issue #41.1: Missed cbid 5 on launch error aborts held ring at outer API exit so
  // etbl_retire_ctx (cuCtxDestroy_v2) completes immediately without deadlock.
  {
    assert(!cuptiActivityRegisterCallbacks(request, done));
    assert(!cuptiActivityEnable(10));
    U dis_before = all_disable_count();
    Handle pb = STREAM;
    Q lp[8] = {(Q)FUNC, 1ULL | (1ULL << 32), 1ULL | (32ULL << 32), 1ULL | (1ULL << 32), 0, 9ULL, 0, 0};
    Q kw[9] = {[1] = 8, [2] = 9, [4] = (Q)FUNC, [6] = (Q)&pb};
    api(6, 307, 0, lp);
    fire(3, 1, kw);
    fire(3, 4, kw);
    // Deliberately skip cbid 5 (simulating driver launch failure) and exit outer API.
    api(6, 307, 1, lp);
    assert(all_disable_count() == dis_before);
    Q destroy_args[] = {8};
    U frees_before = ring_free_count();
    call(6, 11, destroy_args);
    assert(ring_free_count() == frees_before + 1);
    assert(!cuptiFinalize());
  }

  // Issue #47: Exact-sized parameter structs placed flush against a PROT_NONE guard page
  // verify zero out-of-bounds reads and exact stream capture for CUDA 13 batch v2 (796/797,
  // 798/799) and legacy 32-bit async copy APIs (62/64/67).
  {
    assert(!cuptiActivityRegisterCallbacks(request, done));
    assert(!cuptiActivityEnable(10));
    cap_query_mask_reset();
    size_t pg = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *guard = mmap(NULL, 2 * pg, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(guard != MAP_FAILED);
    assert(mprotect(guard + pg, pg, PROT_NONE) == 0);

    // Begin capture on root stream 18 so capture_depth > 0 exercises etbl_api_stream().
    Q beg18[2] = {18, 0};
    call(6, 539, beg18);

    struct { U cbid; size_t sz; size_t stream_off; Q stream_id; } cases[] = {
        {796, 64, 56, 21}, // cuMemcpyBatchAsync_v2 (8 pointers, stream @ args[7])
        {797, 64, 56, 22}, // cuMemcpyBatchAsync_v2_ptsz (8 pointers, stream @ args[7])
        {798, 32, 24, 23}, // cuMemcpy3DBatchAsync_v2 (4 pointers, stream @ args[3])
        {799, 32, 24, 24}, // cuMemcpy3DBatchAsync_v2_ptsz (4 pointers, stream @ args[3])
        { 62, 24, 16, 25}, // cuMemcpyDtoHAsync (void*, u32, u32, CUstream @ args[2])
        { 64, 24, 16, 26}, // cuMemcpyDtoDAsync (u32, u32, u32, pad, CUstream @ args[2])
        { 67, 32, 24, 27}, // cuMemcpyAtoHAsync (void*, void*, u32, u32, CUstream @ args[3])
    };
    U rel_before = ts_release_count();
    U wfi_before = wait_idle_count();
    Handle pb = STREAM;
    for (size_t i = 0; i < sizeof cases / sizeof cases[0]; ++i) {
      // Flush at end of readable page: reading even 1 byte past cases[i].sz triggers SIGSEGV!
      uint8_t *p = guard + pg - cases[i].sz;
      memset(p, 0, cases[i].sz);
      memcpy(p + cases[i].stream_off, &cases[i].stream_id, sizeof(Q));
      api(6, cases[i].cbid, 0, p);
      api(6, cases[i].cbid, 1, p);
      Q k[9] = {[1] = 8, [2] = cases[i].stream_id, [4] = (Q)FUNC, [6] = (Q)&pb};
      fire(3, 4, k);
      fire(3, 5, k);
      assert(ts_release_count() == rel_before && wait_idle_count() == wfi_before);
    }
    assert(cap_query_mask_get() == 0x7fu);

    Q g_out = 0;
    Q end18[2] = {18, (Q)&g_out};
    call(6, 497, end18);
    assert(munmap(guard, 2 * pg) == 0);
    assert(!cuptiFinalize());
  }
  // Issue #49.1: Concurrent multi-thread NVTX START/END markers under tiny 512 B buffers
  // and concurrent non-marker traffic must deliver zero END-before-START inversions and zero drops.
  {
    memset((void *)nvtx_seen_start, 0, sizeof nvtx_seen_start);
    atomic_store(&nvtx_oob_inversions, 0);
    atomic_store(&nvtx_checked_starts, 0);
    atomic_store(&nvtx_checked_ends, 0);
    atomic_store(&small_buf_mode, 1);
    atomic_store(&nvtx_order_check, 1);
    assert(!cuptiActivityRegisterCallbacks(request, done));
    assert(!cuptiActivityEnable(12));
    assert(!cuptiActivityEnable(49));
    pthread_t th[6];
    for (int i = 0; i < 4; ++i)
      assert(!pthread_create(&th[i], NULL, nvtx_order_worker, (void *)(intptr_t)i));
    for (int i = 4; i < 6; ++i)
      assert(!pthread_create(&th[i], NULL, noise_api_worker, NULL));
    for (int i = 0; i < 6; ++i)
      assert(!pthread_join(th[i], NULL));
    assert(!cuptiActivityFlushAll(1));
    size_t dropped = 99;
    assert(!cuptiActivityGetNumDroppedRecords(NULL, 0, &dropped));
    assert(dropped == 0);
    assert(atomic_load(&nvtx_oob_inversions) == 0);
    assert(atomic_load(&nvtx_checked_starts) == 4 * 400 * 2);
    assert(atomic_load(&nvtx_checked_ends) == 4 * 400 * 2);
    atomic_store(&nvtx_order_check, 0);
    atomic_store(&small_buf_mode, 0);
    assert(!cuptiFinalize());
  }

  // Issue #49.2: Rare sync_memory_op allocators armed and decoded accurately with exact
  // guard-page-bounded parameter structs (including 4-byte cuMemFree_params).
  {
    atomic_store(&mem2_log_n, 0);
    atomic_store(&mem2_log_on, 1);
    assert(!cuptiActivityRegisterCallbacks(request, done));
    assert(!cuptiActivityEnable(49));
    U drv_ids[] = {29, 31, 33, 244};
    for (size_t i = 0; i < sizeof drv_ids / sizeof drv_ids[0]; ++i)
      assert(cb_is_enabled(6, drv_ids[i]) == 1);
    U rt_ids[] = {21, 23, 24, 140};
    for (size_t i = 0; i < sizeof rt_ids / sizeof rt_ids[0]; ++i)
      assert(cb_is_enabled(7, rt_ids[i]) == 1);

    size_t pg = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *guard = mmap(NULL, 2 * pg, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(guard != MAP_FAILED);
    assert(mprotect(guard + pg, pg, PROT_NONE) == 0);

    // 1. cuMemAlloc (CBID 29): 4-byte CUdeviceptr_v1* + u32 bytesize
    uint32_t *d32 = (uint32_t *)(guard + pg - 4);
    *d32 = 0x11223344u;
    struct { uint32_t *dptr; uint32_t bytesize; } p29 = {d32, 4096u};
    uint8_t *g29 = guard + pg - sizeof p29;
    // Use separate readable area for d32 so p29 sits flush against guard page.
    uint32_t out_d32 = 0x11223344u;
    p29.dptr = &out_d32;
    memcpy(g29, &p29, sizeof p29);
    call(6, 29, g29);

    // 2. cuMemAllocPitch (CBID 31): u32* dptr, u32* pitch, u32 width, u32 height, u32 elem
    uint32_t out_p31_d = 0x22334455u, out_p31_pitch = 512u;
    struct { uint32_t *d; uint32_t *p; uint32_t w, h, e; } p31 = {&out_p31_d, &out_p31_pitch, 300u, 8u, 4u};
    uint8_t *g31 = guard + pg - sizeof p31;
    memcpy(g31, &p31, sizeof p31);
    call(6, 31, g31);

    // 3. cuMemFree (CBID 33): exact 4-byte struct flush against PROT_NONE page!
    uint32_t p33 = 0x11223344u;
    uint8_t *g33 = guard + pg - 4;
    memcpy(g33, &p33, 4);
    call(6, 33, g33);

    // 4. cuMemAllocPitch_v2 (CBID 244): u64* dptr, size_t* pitch, size_t w, size_t h, u32 elem
    Q out_p244_d = 0x1000244000ULL;
    size_t out_p244_pitch = 1024;
    struct { Q *d; size_t *p; size_t w, h; uint32_t e; } p244 = {&out_p244_d, &out_p244_pitch, 700, 16, 4};
    uint8_t *g244 = guard + pg - sizeof p244;
    memcpy(g244, &p244, sizeof p244);
    call(6, 244, g244);

    // 5. cudaMallocPitch (CBID 21): void** d, size_t* pitch, size_t w, size_t h
    void *out_rt21 = (void *)0x2000210000ULL;
    size_t out_rt21_pitch = 256;
    struct { void **d; size_t *p; size_t w, h; } p21 = {&out_rt21, &out_rt21_pitch, 200, 10};
    uint8_t *g21 = guard + pg - sizeof p21;
    memcpy(g21, &p21, sizeof p21);
    call(7, 21, g21);

    // 6. cudaMallocArray (CBID 23): cudaArray_t* arr, desc*, size_t w, size_t h, u32 flags
    void *out_arr = (void *)0x3000230000ULL;
    int32_t desc[5] = {32, 32, 0, 0, 0}; // 64 bits = 8 bytes/elem
    struct { void **a; const int32_t *d; size_t w, h; uint32_t f; } p23 = {&out_arr, desc, 64, 4, 0};
    uint8_t *g23 = guard + pg - sizeof p23;
    memcpy(g23, &p23, sizeof p23);
    call(7, 23, g23);

    // 7. cudaFreeArray (CBID 24): cudaArray_t arr
    void *p24 = (void *)0x3000230000ULL;
    uint8_t *g24 = guard + pg - sizeof p24;
    memcpy(g24, &p24, sizeof p24);
    call(7, 24, g24);

    // 8. cudaMalloc3D (CBID 140): cudaPitchedPtr* pp, cudaExtent {w, h, d}
    struct { void *ptr; size_t pitch, xsize, ysize; } pp140 = {(void *)0x4001400000ULL, 512, 300, 8};
    struct { void *pp; size_t w, h, d; } p140 = {&pp140, 300, 8, 4};
    uint8_t *g140 = guard + pg - sizeof p140;
    memcpy(g140, &p140, sizeof p140);
    call(7, 140, g140);

    assert(!cuptiActivityFlushAll(1));
    atomic_store(&mem2_log_on, 0);
    assert(atomic_load(&mem2_log_n) == 8);
    Mem2Rec want[8] = {
        {1, 3, 0x11223344ULL, 4096},          // cuMemAlloc (ALLOCATION = 1)
        {1, 3, 0x22334455ULL, 512 * 8},       // cuMemAllocPitch
        {2, 3, 0x11223344ULL, 4096},          // cuMemFree (RELEASE = 2, matched size)
        {1, 3, 0x1000244000ULL, 1024 * 16},   // cuMemAllocPitch_v2
        {1, 3, 0x2000210000ULL, 256 * 10},    // cudaMallocPitch
        {1, 4, 0x3000230000ULL, 64 * 4 * 8},  // cudaMallocArray (ARRAY = 4)
        {2, 4, 0x3000230000ULL, 64 * 4 * 8},  // cudaFreeArray (ARRAY = 4, matched size)
        {1, 3, 0x4001400000ULL, 512 * 8 * 4}, // cudaMalloc3D
    };
    for (int i = 0; i < 8; ++i) {
      assert(mem2_log[i].op == want[i].op);
      assert(mem2_log[i].mkind == want[i].mkind);
      assert(mem2_log[i].addr == want[i].addr);
      assert(mem2_log[i].bytes == want[i].bytes);
    }
    assert(munmap(guard, 2 * pg) == 0);
    assert(!cuptiFinalize());
  }

  // Issue #49.3: Bounded wait fallback in etbl_retire_ctx avoids unbounded hang when
  // an outer API exit callback is dropped while holding r->active > 0, defers free
  // safely without UAF, and reclaims cleanly once active returns to 0.
  {
    assert(!cuptiActivityRegisterCallbacks(request, done));
    assert(!cuptiActivityEnable(10));
    Handle pb = STREAM;
    Q lp[8] = {(Q)FUNC, 1ULL | (1ULL << 32), 1ULL | (32ULL << 32), 1ULL | (1ULL << 32), 0, 9ULL, 0, 0};
    Q kw[9] = {[1] = 8, [2] = 9, [4] = (Q)FUNC, [6] = (Q)&pb};
    api(6, 307, 0, lp);
    fire(3, 1, kw);
    fire(3, 4, kw);
    // Deliberately hold r->active == 1 (simulating dropped outer exit during en_all(0)).
    U frees_before = ring_free_count();
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    pthread_t rt;
    assert(!pthread_create(&rt, NULL, retire_ctx_thread, (void *)8));
    assert(!pthread_join(rt, NULL));
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double ms = (double)(t1.tv_sec - t0.tv_sec) * 1e3 + (double)(t1.tv_nsec - t0.tv_nsec) / 1e6;
    assert(ms >= 80.0 && ms < 2000.0);
    assert(ring_free_count() == frees_before); // deferred, no premature cuMemFreeHost UAF
    // Now release the held ring on outer exit and finalize cleanly.
    api(6, 307, 1, lp);
    assert(!cuptiFinalize());
  }
  // Issue #55: Hopper/CUDA 13 CUPTI parity regressions (D2D/Default/Pinned memcpy,
  // Kernel11 224 B + priority, sharedMemoryConfig/Executed, unified default streamId, CGA/channel).
  {
    assert(!cuptiActivityRegisterCallbacks(request, done));
    assert(!cuptiActivityEnable(10));
    assert(!cuptiActivityEnable(1));
    assert(!cuptiActivityEnable(2));
    assert(!cuptiActivityEnable(38));
    atomic_store(&i55_log_n, 0);
    atomic_store(&i55_log_on, 1);
    Handle pb = STREAM;
    Handle drv_def = (Handle)0xdead0008ULL;
    // 1. Default-stream kernel launch with CGA cluster (4,1,1) + high dynamic SMEM (90000 B on sm_120 -> 102400 B)
    assert(!cuptiActivityEnableLaunchAttributes(1));
    typedef struct { U id, pad; Q value[8]; } TestLaunchAttr;
    TestLaunchAttr cl_attr = {.id = 4};
    U cl_dims[3] = {4, 1, 1};
    memcpy(cl_attr.value, cl_dims, sizeof cl_dims);
    rupti_launch_config lcfg = {
        .grid = {4, 1, 1}, .block = {128, 1, 1}, .smem = 90000,
        .stream = NULL, .attrs = &cl_attr, .count = 1,
    };
    Q ex_params[4] = {(Q)(uintptr_t)&lcfg, (Q)(Handle)45, 0, 0};
    Q kw_def[9] = {[1] = 8, [2] = (Q)drv_def, [4] = (Q)(Handle)45, [6] = (Q)&pb};
    api(6, 652, 0, ex_params);
    fire(3, 1, kw_def);
    fire(3, 4, kw_def);
    fire(3, 5, kw_def);
    api(6, 652, 1, ex_params);

    // 2. Priority stream (-3) kernel launch
    rupti_launch_config pcfg = {
        .grid = {1, 1, 1}, .block = {32, 1, 1}, .smem = 0,
        .stream = (Handle)0x7777ULL, .attrs = NULL, .count = 0,
    };
    Q pex_params[4] = {(Q)(uintptr_t)&pcfg, (Q)(Handle)45, 0, 0};
    Q kw_prio[9] = {[1] = 8, [2] = (Q)(Handle)0x7777ULL, [4] = (Q)(Handle)45, [6] = (Q)&pb};
    api(6, 652, 0, pex_params);
    fire(3, 1, kw_prio);
    fire(3, 4, kw_prio);
    fire(3, 5, kw_prio);
    api(6, 652, 1, pex_params);

    // 2b. Default-limit kernel launch (FUNC: max_dyn_smem=49152, smem=0 -> shmemLimitConfig=0)
    rupti_launch_config dcfg = {
        .grid = {1, 1, 1}, .block = {32, 1, 1}, .smem = 0,
        .stream = (Handle)0x8888ULL, .attrs = NULL, .count = 0,
    };
    Q dex_params[4] = {(Q)(uintptr_t)&dcfg, (Q)FUNC, 0, 0};
    Q kw_dflt[9] = {[1] = 8, [2] = (Q)(Handle)0x8888ULL, [4] = (Q)FUNC, [6] = (Q)&pb};
    api(6, 652, 0, dex_params);
    fire(3, 1, kw_dflt);
    fire(3, 4, kw_dflt);
    fire(3, 5, kw_dflt);
    api(6, 652, 1, dex_params);

    // 3. Runtime D2D memcpy (rt_kind=3) on compute engine (dom 3) -> MUST emit DTOD=8 (NOT H2A=3!), channelType=1
    Q d2d_args[5] = {0x3000ULL, 0x3000ULL, 4096, 3, 0};
    api(7, 41, 0, d2d_args);
    fire(3, 1, kw_def);
    fire(3, 4, kw_def);
    fire(3, 5, kw_def);
    api(7, 41, 1, d2d_args);

    // 4. Runtime cudaMemcpyDefault (rt_kind=4): Pinned(0x2000) -> Device(0x3000) on copy engine (dom 8)
    Q def_h2d[5] = {0x3000ULL, 0x2000ULL, 8192, 4, 0};
    Q mcw[6] = {[1] = 8, [2] = (Q)drv_def, [3] = 8192, [4] = 0, [5] = (Q)&pb};
    Q mcw_end[5] = {[1] = 8, [4] = (Q)&pb};
    api(7, 41, 0, def_h2d);
    fire(8, 1, mcw);
    fire(8, 2, mcw);
    fire(8, 3, mcw_end);
    api(7, 41, 1, def_h2d);

    // 5. Runtime cudaMemcpyDefault (rt_kind=4): Device(0x3000) -> Pageable(0x1000) on copy engine (dom 8)
    Q def_d2h[5] = {0x1000ULL, 0x3000ULL, 2048, 4, 0};
    Q mcw2[6] = {[1] = 8, [2] = (Q)drv_def, [3] = 2048, [4] = 0, [5] = (Q)&pb};
    api(7, 41, 0, def_d2h);
    fire(8, 1, mcw2);
    fire(8, 2, mcw2);
    fire(8, 3, mcw_end);
    api(7, 41, 1, def_d2h);

    // 6. Default-stream memset + cudaStreamSynchronize(NULL)
    Q msa[4] = {0x3000ULL, 0xaa, 1024, 0};
    Q msw[10] = {[1] = 8, [2] = (Q)drv_def, [5] = (1ULL | (0xaaULL << 32)), [6] = 1024, [7] = 1, [9] = (Q)&pb};
    Q msw_end[6] = {[1] = 8, [5] = (Q)&pb};
    api(7, 51, 0, msa);
    fire(9, 3, msw);
    fire(9, 1, msw);
    fire(9, 2, msw_end);
    api(7, 51, 1, msa);
    Q sync_null[1] = {0};
    api(7, 131, 0, sync_null);
    api(7, 131, 1, sync_null);
    // Blocking #2 check: cudaDeviceSynchronize (act=4) emits UINT32_MAX streamId, not def_sid
    api(7, 165, 0, sync_null);
    api(7, 165, 1, sync_null);

    assert(!cuptiActivityFlushAll(1));
    atomic_store(&i55_log_on, 0);

    U def_sid = 0, drv_sid = 0, prio_sid = 0, dflt_sid = 0, ver = 0;
    assert(!cuptiGetStreamId((Handle)8, NULL, &def_sid));
    assert(!cuptiGetStreamId((Handle)8, drv_def, &drv_sid));
    assert(!cuptiGetStreamId((Handle)8, (Handle)0x7777ULL, &prio_sid));
    assert(!cuptiGetStreamId((Handle)8, (Handle)0x8888ULL, &dflt_sid));
    assert(!cuptiGetVersion(&ver));
    assert(def_sid > 0 && def_sid == drv_sid && prio_sid != def_sid && dflt_sid != def_sid && dflt_sid != prio_sid);

    U n = atomic_load(&i55_log_n);
    assert(n == 9);
    // Find each record type (sync may be emitted inline before flush of HW ring)
    U saw_k_def = 0, saw_k_prio = 0, saw_k_dflt = 0, saw_d2d = 0, saw_h2d_pin = 0, saw_d2h_page = 0, saw_ms = 0, saw_sync = 0, saw_ctx_sync = 0;
    for (U i = 0; i < n; ++i) {
      I55Rec *r = &i55_log[i];
      if (r->kind == 10 && r->stream == def_sid) {
        assert(r->a == 2);       // CU_SHARED_MEM_CONFIG_EIGHT_BYTE_BANK_SIZE (NOT carveout 100!)
        assert(r->b == 102400);  // sm_120 snapped carveout for 90000 B + 100% carveout
        assert(r->c == 1 && r->d == 100);
        assert(r->e == 1);       // CUPTI_CHANNEL_TYPE_COMPUTE
        assert(r->h == 1);       // CUPTI_FUNC_SHMEM_LIMIT_OPTIN (90000 B > 48 KiB)
        assert(r->f == 8 && r->g == 4);
        assert(r->lmem == 132ULL * 2048ULL * 1024ULL);
        if (ver >= 130000) assert(r->prio == 0);
        ++saw_k_def;
      } else if (r->kind == 10 && r->stream == prio_sid) {
        assert(r->a == 2 && r->e == 1 && r->h == 1);
        if (ver >= 130000) assert(r->prio == -3);
        ++saw_k_prio;
      } else if (r->kind == 10 && r->stream == dflt_sid) {
        assert(r->a == 2 && r->e == 1 && r->h == 0);
        ++saw_k_dflt;
      } else if (r->kind == 1 && r->a == 8) {
        assert(r->stream == def_sid && r->b == 3 && r->c == 3 && r->e == 1);
        ++saw_d2d;
      } else if (r->kind == 1 && r->a == 1) {
        assert(r->stream == def_sid && r->b == 2 && r->c == 3 && r->e == 2);
        ++saw_h2d_pin;
      } else if (r->kind == 1 && r->a == 2) {
        assert(r->stream == def_sid && r->b == 3 && r->c == 1 && r->e == 2);
        ++saw_d2h_page;
      } else if (r->kind == 2) {
        assert(r->stream == def_sid && r->e == 1);
        ++saw_ms;
      } else if (r->kind == 38 && r->a == 3) {
        assert(r->stream == def_sid);
        ++saw_sync;
      } else if (r->kind == 38 && r->a == 4) {
        assert(r->stream == UINT32_MAX);
        ++saw_ctx_sync;
      } else {
        assert(0);
      }
    }
    assert(saw_k_def == 1 && saw_k_prio == 1 && saw_k_dflt == 1 && saw_d2d == 1 && saw_h2d_pin == 1 &&
           saw_d2h_page == 1 && saw_ms == 1 && saw_sync == 1 && saw_ctx_sync == 1);
    assert(!cuptiFinalize());
  }
  // Issue #85: >256 sequential cuptiActivityEnableContext + cuCtxDestroy_v2 cycles must reclaim slots.
  for (uintptr_t i = 0; i < 300; ++i) {
    Handle c = (Handle)(0x100000ULL + i * 16ULL);
    assert(!cuptiActivityEnableContext(c, 49));
    Q destroy_args[1] = {(Q)c};
    int rc = 0;
    Q data[15] = {[0] = sizeof data, [5] = (Q)&rc, [7] = (Q)destroy_args,
                  [8] = (Q)c, [10] = 322};
    fire(6, 322, data);
    data[10] = 322 | (UINT64_C(1) << 32);
    fire(6, 322, data);
  }
  puts("Mock QMD v3/v4/v5: kernel=5240 memset=480 rt=664 WFI=0 drops=0, sync=92 events=8");
}
#endif
