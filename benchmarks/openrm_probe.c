#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <time.h>
#include <unistd.h>
#include "rupti.h"

#define NV_ESC_RM_CONTROL 0xc020462aUL
#define NV_ESC_RM_ALLOC   0xc020462bUL

typedef struct {
    uint32_t hRoot, hObjectParent, hObjectNew, hClass;
    uint64_t pAllocParms;
    uint32_t paramsSize, status;
} nv_rm_alloc_t;

typedef struct {
    uint32_t hClient, hObject, cmd, flags;
    uint64_t params;
    uint32_t paramsSize, status;
} nv_rm_ctrl_t;

typedef struct {
    uint32_t deviceId, hClientShare, hTargetClient, hTargetDevice, flags;
    uint64_t vaSpaceSize, vaStartInternal, vaLimitInternal;
    uint32_t vaMode;
} nv0080_alloc_t;

typedef struct { uint32_t subDeviceId; } nv2080_alloc_t;

typedef struct {
    uint32_t owner, type, flags, width, height;
    int32_t  pitch;
    uint32_t attr, attr2, format, comprCovg, zcullCovg;
    uint64_t rangeLo, rangeHi, size, alignment, offset, limit, address;
    uint32_t ctagOffset, hVASpace, internalflags, tag;
    int32_t  numaNode;
} nv_mem_alloc_t;

typedef struct {
    uint32_t architecture, implementation, revision;
    uint8_t  subrevision;
} nv2080_arch_info_t;

typedef struct {
    uint32_t flags, pad;
    uint64_t route;
} nv2080_gr_route_info_t;

typedef struct {
    nv2080_gr_route_info_t grRouteInfo;
    uint32_t gpcMask, pad;
} nv2080_gpc_mask_t;

typedef struct {
    nv2080_gr_route_info_t grRouteInfo;
    uint32_t gpcId, tpcMask;
} nv2080_tpc_mask_t;

static uint64_t mono_raw_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int parse_pos_int(const char *s) {
    int v = 0;
    while (s && *s >= '0' && *s <= '9') { v = v * 10 + (*s - '0'); s++; }
    return v;
}

static int rm_alloc(int fd, uint32_t root, uint32_t parent, uint32_t obj,
                    uint32_t cls, void *p, uint32_t sz, uint32_t *out_obj) {
    nv_rm_alloc_t a;
    memset(&a, 0, sizeof(a));
    a.hRoot = root; a.hObjectParent = parent; a.hObjectNew = obj; a.hClass = cls;
    a.pAllocParms = (uint64_t)(uintptr_t)p; a.paramsSize = sz; a.status = 0xffffffffu;
    if (ioctl(fd, NV_ESC_RM_ALLOC, &a) < 0) return -errno;
    if (out_obj) *out_obj = a.hObjectNew;
    return (int)a.status;
}

static int rm_ctrl(int fd, uint32_t client, uint32_t obj, uint32_t cmd, void *p, uint32_t sz) {
    nv_rm_ctrl_t c;
    memset(&c, 0, sizeof(c));
    c.hClient = client; c.hObject = obj; c.cmd = cmd;
    c.params = (uint64_t)(uintptr_t)p; c.paramsSize = sz; c.status = 0xffffffffu;
    if (ioctl(fd, NV_ESC_RM_CONTROL, &c) < 0) return -errno;
    return (int)c.status;
}

static int rm_alloc_sysmem(int fd, uint32_t client, uint32_t parent, uint32_t cls,
                           uint32_t hmem, uint64_t bytes, int contiguous, int cached, int readonly) {
    nv_mem_alloc_t m;
    memset(&m, 0, sizeof(m));
    m.owner = client;
    /* nvos.h: LOCATION_PCI=(1<<25), PHYSICALITY=(1 noncontig | 2 contig)<<27, COHERENCY=(0 uncached | 1 cached)<<29 */
    m.attr = (1u << 25) | ((contiguous ? 2u : 1u) << 27) | ((cached ? 1u : 0u) << 29);
    /* NVOS32_ATTR2_GPU_CACHEABLE_NO=(2<<2), PROTECTION_USER_READ_ONLY=(1<<22) */
    m.attr2 = (2u << 2) | (readonly ? (1u << 22) : 0u);
    m.size = bytes;
    return rm_alloc(fd, client, parent, hmem, cls, &m, sizeof(m), NULL);
}

int main(int argc, char **argv) {
    int seconds = argc > 1 ? parse_pos_int(argv[1]) : 3;
    if (seconds < 1) seconds = 1;

    int fd = open("/dev/nvidiactl", O_RDWR | O_CLOEXEC);
    printf("[1] open(/dev/nvidiactl) = %d\n", fd);
    if (fd < 0) { perror("open /dev/nvidiactl"); return 1; }

    uint32_t client = 0, root_param = 0;
    int rc = rm_alloc(fd, 0, 0, 0, 0x41, &root_param, sizeof(root_param), &client);
    if (rc != 0) rc = rm_alloc(fd, 0, 0, 0, 0x41, NULL, 0, &client);
    printf("[2] NV01_ROOT_CLIENT alloc rc=0x%x client=0x%x\n", rc, client);
    if (rc != 0 || client == 0) { close(fd); return 2; }

    uint32_t gpu_ids[32];
    memset(gpu_ids, 0xff, sizeof(gpu_ids));
    rc = rm_ctrl(fd, client, client, 0x00000201, gpu_ids, sizeof(gpu_ids));
    printf("[2] GPU_GET_ATTACHED_IDS rc=0x%x gpu0=0x%x\n", rc, gpu_ids[0]);
    if (rc != 0 || gpu_ids[0] == 0xffffffffu) { close(fd); return 2; }

    int dev_fd = open("/dev/nvidia0", O_RDWR | O_CLOEXEC);
    printf("[2] open(/dev/nvidia0) = %d\n", dev_fd);

    uint32_t hdev = 0x10000001u, hsub = 0x10000002u;
    nv0080_alloc_t devp;
    memset(&devp, 0, sizeof(devp));
    rc = rm_alloc(fd, client, client, hdev, 0x80, &devp, sizeof(devp), NULL);
    printf("[2] NV01_DEVICE_0 alloc rc=0x%x\n", rc);
    if (rc != 0) { if (dev_fd >= 0) close(dev_fd); close(fd); return 3; }

    nv2080_alloc_t subp = { .subDeviceId = 0 };
    rc = rm_alloc(fd, client, hdev, hsub, 0x2080, &subp, sizeof(subp), NULL);
    printf("[2] NV20_SUBDEVICE_0 alloc rc=0x%x\n", rc);
    if (rc != 0) { if (dev_fd >= 0) close(dev_fd); close(fd); return 3; }

    nv2080_arch_info_t arch;
    memset(&arch, 0, sizeof(arch));
    rc = rm_ctrl(fd, client, hsub, 0x20801701, &arch, sizeof(arch));
    printf("[2] ARCH_INFO rc=0x%x arch=0x%x impl=0x%x rev=0x%x\n",
           rc, arch.architecture, arch.implementation, arch.revision);

    /* 1. PTIMER + 128-bit affine clock correlation */
    rupti_sample s0 = {0}, s1 = {0};
    uint64_t wmin = ~0ULL, wmax = 0, wsum = 0;
    for (int i = 0; i < 10; i++) {
        rupti_sample s = {0}; uint64_t w = 0;
        rc = rupti_rm_sample(fd, client, hsub, mono_raw_ns, &s, &w);
        if (rc != 0) { printf("[3] rupti_rm_sample iter %d failed rc=0x%x\n", i, rc); break; }
        if (i == 0) s0 = s;
        s1 = s;
        if (w < wmin) wmin = w;
        if (w > wmax) wmax = w;
        wsum += w;
        usleep(1000);
    }
    printf("[3] PTIMER sample: d_cpu=%llu ns, d_gpu=%llu ns, width min/avg/max=%llu/%llu/%llu ns\n",
           (unsigned long long)(s1.cpu - s0.cpu), (unsigned long long)(s1.gpu - s0.gpu),
           (unsigned long long)wmin, (unsigned long long)(wsum / 10), (unsigned long long)wmax);
    rupti_correlation corr;
    memset(&corr, 0, sizeof(corr));
    rc = rupti_rm_correlation(fd, client, hsub, &corr);
    printf("[3] rupti_rm_correlation rc=0x%x clock=%u count=%u\n", rc, corr.clock, corr.count);
    if (s1.gpu > s0.gpu) {
        int cal_rc = rupti_calibrate(s0.gpu, s0.cpu, s1.gpu, s1.cpu);
        uint64_t mapped = 0;
        int map_rc = rupti_gpu_to_cpu(s1.gpu, &mapped);
        printf("[3] rupti_calibrate=%d gpu_to_cpu=%d err=%lld ns\n",
               cal_rc, map_rc, (long long)(mapped - s1.cpu));
    }

    /* 2. FECS Event Buffer (0x90CD) via NV01_MEMORY_DEVICELESS (0x90ce) */
    uint32_t h_fecs_hdr = 0x20000001u, h_fecs_rec = 0x20000002u, h_fecs = 0x20000003u;
    uint32_t fecs_count = 2048;
    int f_rc1 = rm_alloc_sysmem(fd, client, client, 0x90ce, h_fecs_hdr, 4096, 0, 1, 1);
    int f_rc2 = rm_alloc_sysmem(fd, client, client, 0x90ce, h_fecs_rec, (uint64_t)fecs_count * 32ULL, 0, 1, 1);
    printf("[4] FECS NV01_MEMORY_DEVICELESS(0x90ce) alloc hdr=0x%x rec=0x%x\n", f_rc1, f_rc2);
    if (f_rc1 == 0 && f_rc2 == 0) {
        int mfd1 = open("/dev/nvidiactl", O_RDWR | O_CLOEXEC);
        int mfd2 = open("/dev/nvidiactl", O_RDWR | O_CLOEXEC);
        rupti_rm rm_f = { .fd = fd, .client = client, .parent = client, .object = h_fecs };
        rupti_mapping map_hdr = { .device = client, .memory = h_fecs_hdr, .size = 4096 };
        rupti_mapping map_rec = { .device = client, .memory = h_fecs_rec, .size = (uint64_t)fecs_count * 32ULL };
        int mr1 = rupti_rm_map(&rm_f, mfd1, &map_hdr);
        int mr2 = rupti_rm_map(&rm_f, mfd2, &map_rec);
        printf("[4] FECS rupti_rm_map hdr=%d (%p) rec=%d (%p)\n", mr1, map_hdr.address, mr2, map_rec.address);
        if (mr1 == 0 && mr2 == 0) {
            int forc = rupti_fecs_open(&rm_f, hsub, h_fecs_hdr, h_fecs_rec, fecs_count);
            printf("[4] rupti_fecs_open rc=0x%x\n", forc);
            if (forc == 0) {
                uint64_t t_end = mono_raw_ns() + (uint64_t)seconds * 1000000000ULL;
                uint64_t fecs_recs = 0, fecs_active_ns = 0, fecs_phase_ns = 0;
                rupti_fecs_state st; memset(&st, 0, sizeof(st));
                rupti_fecs_header snap; memset(&snap, 0, sizeof(snap));
                while (mono_raw_ns() < t_end) {
                    rupti_fecs_record rec; int ready = 0;
                    int prc = rupti_fecs_pop(&rm_f, (const rupti_fecs_header *)map_hdr.address,
                                             (const rupti_fecs_record *)map_rec.address,
                                             fecs_count, &rec, &ready, &snap);
                    if (prc != 0) { printf("[4] rupti_fecs_pop rc=0x%x\n", prc); break; }
                    if (ready) {
                        uint64_t durs[2] = {0, 0};
                        rupti_fecs_step(&st, &rec, durs);
                        fecs_recs++; fecs_active_ns += durs[0]; fecs_phase_ns += durs[1];
                    } else {
                        usleep(200);
                    }
                }
                printf("[4] FECS %ds result: decoded_records=%llu hdr_count=%llu hdr_dropped=%llu active_ns=%llu phase_ns=%llu resets=%llu\n",
                       seconds, (unsigned long long)fecs_recs, (unsigned long long)snap.count,
                       (unsigned long long)snap.dropped, (unsigned long long)fecs_active_ns,
                       (unsigned long long)fecs_phase_ns, (unsigned long long)st.resets);
                rupti_fecs_enable(&rm_f, 0);
                rupti_rm_free(&rm_f);
            }
            rupti_rm_unmap(&rm_f, &map_rec);
            rupti_rm_unmap(&rm_f, &map_hdr);
        }
        if (mfd1 >= 0) close(mfd1);
        if (mfd2 >= 0) close(mfd2);
        rupti_rm r1 = { fd, client, client, h_fecs_hdr }, r2 = { fd, client, client, h_fecs_rec };
        rupti_rm_free(&r1); rupti_rm_free(&r2);
    }

    /* 3. GR Topology (0x2080122a / 0x2080122b) */
    nv2080_gpc_mask_t gm; memset(&gm, 0, sizeof(gm));
    rc = rm_ctrl(fd, client, hsub, 0x2080122a, &gm, sizeof(gm));
    size_t n_gpc = 0; uint32_t max_tpc = 0;
    for (uint32_t g = 0; g < 32; g++) {
        if (gm.gpcMask & (1u << g)) {
            nv2080_tpc_mask_t tm; memset(&tm, 0, sizeof(tm)); tm.gpcId = g;
            if (rm_ctrl(fd, client, hsub, 0x2080122b, &tm, sizeof(tm)) == 0 && tm.tpcMask) {
                uint32_t cnt = (uint32_t)__builtin_popcount(tm.tpcMask);
                n_gpc++;
                if (cnt > max_tpc) max_tpc = cnt;
            }
        }
    }
    printf("[5] GR topology (0x2080122a/b): rc=0x%x gpc_mask=0x%x active_gpcs=%zu max_tpc=%u\n",
           rc, gm.gpcMask, n_gpc, max_tpc);

    /* 4. MAXWELL_PROFILER_DEVICE (0xB2CC) + PMA Stream + SMPC + HS Credits */
    uint32_t h_pm = 0x30000001u, h_pma_buf = 0x30000002u, h_pma_avail = 0x30000003u;
    rupti_rm rm_pm = { .fd = fd, .client = client, .parent = hsub, .object = h_pm };
    rc = rupti_pm_open(&rm_pm, 0, 0, 0);
    printf("[5] rupti_pm_open (0xB2CC) rc=0x%x\n", rc);
    if (rc == 0) {
        uint8_t permit[3] = {0, 0, 0};
        int prc = rupti_pm_permission(&rm_pm, permit);
        printf("[5] rupti_pm_permission rc=0x%x permit=[%u,%u,%u]\n", prc, permit[0], permit[1], permit[2]);

        uint64_t pma_size = 4ULL * 1024ULL * 1024ULL;
        int a1 = rm_alloc_sysmem(fd, client, hdev, 0x3e, h_pma_buf, pma_size, 0, 1, 0);
        int a2 = rm_alloc_sysmem(fd, client, hdev, 0x3e, h_pma_avail, 4096, 1, 0, 1);
        printf("[5] PMA sysmem alloc buf=0x%x avail=0x%x\n", a1, a2);
        if (a1 == 0 && a2 == 0) {
            int mfd_buf = open("/dev/nvidiactl", O_RDWR | O_CLOEXEC);
            rupti_mapping map_buf = { .device = hdev, .memory = h_pma_buf, .size = pma_size };
            int mb_rc = rupti_rm_map(&rm_pm, mfd_buf, &map_buf);
            printf("[5] PMA rupti_rm_map rc=%d addr=%p\n", mb_rc, map_buf.address);

            rupti_pma pma; memset(&pma, 0, sizeof(pma));
            pma.memory = h_pma_buf; pma.size = pma_size; pma.available = h_pma_avail;
            int src = rupti_pm_start(&rm_pm, &pma, 0);
            printf("[5] rupti_pm_start(pc=0, SMPC) rc=0x%x channel=%u va=0x%llx\n",
                   src, pma.channel, (unsigned long long)pma.va);
            if (src == 0) {
                uint16_t creds[64];
                for (size_t i = 0; i < n_gpc && i < 64; i++) creds[i] = 8;
                int crc = rupti_pm_credits(&rm_pm, pma.channel, creds, n_gpc < 64 ? n_gpc : 64);
                rupti_cursor cur; memset(&cur, 0, sizeof(cur));
                cur.channel = pma.channel; cur.update = 1; cur.return_put = 1;
                int urc = rupti_pm_update(&rm_pm, &cur);
                printf("[5] rupti_pm_credits rc=0x%x rupti_pm_update rc=0x%x avail=%llu put=%llu overflow=%u\n",
                       crc, urc, (unsigned long long)cur.available, (unsigned long long)cur.put, cur.overflow);
                int stop_rc = rupti_pm_stop(&rm_pm, pma.channel, 0);
                printf("[5] rupti_pm_stop(pc=0) rc=0x%x\n", stop_rc);
            }
            if (mb_rc == 0) rupti_rm_unmap(&rm_pm, &map_buf);
            if (mfd_buf >= 0) close(mfd_buf);
            rupti_rm r1 = { fd, client, hdev, h_pma_buf }, r2 = { fd, client, hdev, h_pma_avail };
            rupti_rm_free(&r1); rupti_rm_free(&r2);
        }
        rupti_rm_free(&rm_pm);
    }

    rupti_rm r_sub = { fd, client, hdev, hsub };
    rupti_rm r_dev = { fd, client, client, hdev };
    rupti_rm r_cli = { fd, client, client, client };
    rupti_rm_free(&r_sub); rupti_rm_free(&r_dev); rupti_rm_free(&r_cli);
    if (dev_fd >= 0) close(dev_fd);
    close(fd);
    printf("[DONE] openrm_probe completed cleanly\n");
    return 0;
}
