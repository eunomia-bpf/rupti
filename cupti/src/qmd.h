// Clean-room multi-architecture QMD hardware graph-kernel timestamping.
// Redirects graph kernel QMD entry PC to a minimal 6-register start-timestamp
// trampoline and arms the QMD completion semaphore, avoiding PTX marker launches.

typedef int (*EtblCbl72Fn)(void *, uint32_t);
typedef int (*EtblT304InitFn)(uint32_t);
typedef int (*EtblT304WriteFn)(void *, void **, uint64_t, const void *, uint32_t, uint32_t);
typedef int (*EtblModLoadFn)(void *, void **, const void *, uint32_t, uint32_t, uint32_t);
typedef int (*EtblModGetFuncFn)(void *, void *, const char *, void **);
typedef int (*EtblModGetCodeVaFn)(void *, uint64_t *);

extern uint32_t hw_qmd_arch(uint32_t, uint32_t);
extern uint64_t hw_qmd_cb0_va(uint16_t, uint32_t, uint32_t);
extern uint64_t hw_qmd_cb0_ts_offset(uint16_t);
__asm__(".hidden hw_qmd_cb0_pc_offset");
__asm__(".hidden hw_qmd_decode_prog");
extern uint64_t hw_qmd_cb0_pc_offset(uint16_t);
extern uint64_t hw_qmd_decode_prog(uint16_t, uint32_t, uint32_t);
extern bool hw_qmd_patch_prog(uint16_t, uint64_t, uint32_t, uint32_t *, uint32_t *);

static const void **etbl_cbl;
static const void **etbl_mod;
static const void **etbl_304;
static atomic_bool etbl_qmd_build_lock;
static uint8_t etbl_qmd_cubin_buf[2048];

typedef struct {
    uint64_t begin;
    uint32_t lo, hi, ctrl;
} QmdSlot;
__asm__(".hidden hw_qmd_prepare_slot");
__asm__(".hidden hw_qmd_extract_dims");
__asm__(".hidden hw_qmd_can_patch_rel0");
extern bool hw_qmd_prepare_slot(uint16_t, uint64_t, size_t, uint32_t, uint32_t, QmdSlot *);
extern bool hw_qmd_can_patch_rel0(uint16_t, uint64_t, uint64_t, uint32_t, uint32_t, uint32_t);

#define QMD_NODE_CACHE_CAP 512u
typedef struct {
    const void *qmd_cpu, *fn;
    uint64_t generation, tramp_va, cb0, ts_ptr, pc_ptr;
    uint32_t grid[3], block[2];
    uint16_t ver, prog_off, rel_off, ctrl_off;
    uint32_t p_lo, p_hi, source_hi;
    const Graph *owner;
    uint32_t ordinal, index;
    Work tpl;
} QmdNodeCache;

static pthread_key_t qmd_key;
static pthread_once_t qmd_key_once = PTHREAD_ONCE_INIT;
static int qmd_key_error;
static void qmd_free_cache(void *p) {
    munmap(p, sizeof(QmdNodeCache) * QMD_NODE_CACHE_CAP);
}
static void qmd_make_key(void) {
    qmd_key_error = pthread_key_create(&qmd_key, qmd_free_cache);
}
static QmdNodeCache *qmd_get_cache(EtblTls *tls) {
    if (__builtin_expect(tls->qmd_cache != NULL, 1))
        return tls->qmd_cache;
    pthread_once(&qmd_key_once, qmd_make_key);
    if (qmd_key_error)
        return NULL;
    void *p = mmap(NULL, sizeof(QmdNodeCache) * QMD_NODE_CACHE_CAP, PROT_READ | PROT_WRITE,
                   MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED)
        return NULL;
    if (pthread_setspecific(qmd_key, p)) {
        qmd_free_cache(p);
        return NULL;
    }
    tls->qmd_cache = p;
    return p;
}

static const uint64_t qmd_code_sm100_120[24][2] = {
    {0x0000000000007805ULL, 0x003fde0000015200ULL}, // CS2R R0, SR_GLOBALTIMERLO
    {0x00005300ff0077acULL, 0x003e240008000a00ULL}, // LDCU.64 UR0, c[0x0][0x298]
    {0x0000000000027919ULL, 0x0032240000002500ULL}, // S2R R2, SR_CTAID.X
    {0x0000000000037919ULL, 0x0032240000002600ULL}, // S2R R3, SR_CTAID.Y
    {0x0000000000047919ULL, 0x0032240000002700ULL}, // S2R R4, SR_CTAID.Z
    {0x0000000302057212ULL, 0x003fde00078efcffULL}, // LOP3.LUT R5, R2, R3, RZ, 0xfc
    {0x0000000405057212ULL, 0x003fde00078efcffULL}, // LOP3.LUT R5, R5, R4, RZ, 0xfc
    {0x000000000500780cULL, 0x003fde0003f04270ULL}, // ISETP.GT.AND P0, PT, R5, 0, PT
    {0x0000000000000959ULL, 0x003fea000b800000ULL}, // @P0 JMXU UR0
    {0x0000000000027919ULL, 0x0032240000002000ULL}, // S2R R2, SR_TID
    {0x000000000200780cULL, 0x003fde0003f02270ULL}, // ISETP.EQ.AND P0, PT, R2, 0, PT
    {0x00005c00ff020b82ULL, 0x0032240000000a00ULL}, // @P0 LDC.64 R2, c[0x0][0x170]
    {0x0000000002000386ULL, 0x0033e40000100b00ULL}, // @P0 STG.E.64 [R2], R0
    {0x0000000000007959ULL, 0x003fea000b800000ULL}, // JMXU UR0
    {0xfffffffc00fc7947ULL, 0x000fc0000383ffffULL}, // BRA self
    {0x0000000000007918ULL, 0x000fc00000000000ULL}, {0x0000000000007918ULL, 0x000fc00000000000ULL},
    {0x0000000000007918ULL, 0x000fc00000000000ULL}, {0x0000000000007918ULL, 0x000fc00000000000ULL},
    {0x0000000000007918ULL, 0x000fc00000000000ULL}, {0x0000000000007918ULL, 0x000fc00000000000ULL},
    {0x0000000000007918ULL, 0x000fc00000000000ULL}, {0x0000000000007918ULL, 0x000fc00000000000ULL},
    {0x0000000000007918ULL, 0x000fc00000000000ULL},
};

static const uint64_t qmd_code_sm90[24][2] = {
    {0x0000000000007805ULL, 0x003fde0000015200ULL}, // CS2R R0, SR_GLOBALTIMERLO
    {0x0000000000027919ULL, 0x0032240000002500ULL}, // S2R R2, SR_CTAID.X
    {0x0000000000037919ULL, 0x0032240000002600ULL}, // S2R R3, SR_CTAID.Y
    {0x0000000000047919ULL, 0x0032240000002700ULL}, // S2R R4, SR_CTAID.Z
    {0x0000000302057212ULL, 0x003fde00078efcffULL}, // LOP3.LUT R5, R2, R3, RZ, 0xfc
    {0x0000000405057212ULL, 0x003fde00078efcffULL}, // LOP3.LUT R5, R5, R4, RZ, 0xfc
    {0x000000000500780cULL, 0x003fde0003f04270ULL}, // ISETP.GT.AND P0, PT, R5, 0, PT
    {0x0000460100000b4aULL, 0x003fe40003800000ULL}, // @P0 JMP.U c[0x0][0x118]
    {0x0000000000027919ULL, 0x0032240000002000ULL}, // S2R R2, SR_TID
    {0x000000000200780cULL, 0x003fde0003f02270ULL}, // ISETP.EQ.AND P0, PT, R2, 0, PT
    {0x00004800ff020b82ULL, 0x0032240000000a00ULL}, // @P0 LDC.64 R2, c[0x0][0x120]
    {0x0000000002000386ULL, 0x0033e40000100b00ULL}, // @P0 STG.E.64 [R2], R0
    {0x0000460000007b4aULL, 0x003fe40003800000ULL}, // JMP c[0x0][0x118]
    {0xfffffffc00fc7947ULL, 0x000fc0000383ffffULL}, // BRA self
    {0x0000000000007918ULL, 0x000fc00000000000ULL}, {0x0000000000007918ULL, 0x000fc00000000000ULL},
    {0x0000000000007918ULL, 0x000fc00000000000ULL}, {0x0000000000007918ULL, 0x000fc00000000000ULL},
    {0x0000000000007918ULL, 0x000fc00000000000ULL}, {0x0000000000007918ULL, 0x000fc00000000000ULL},
    {0x0000000000007918ULL, 0x000fc00000000000ULL}, {0x0000000000007918ULL, 0x000fc00000000000ULL},
    {0x0000000000007918ULL, 0x000fc00000000000ULL}, {0x0000000000007918ULL, 0x000fc00000000000ULL},
};

static const uint64_t qmd_code_sm80_89[24][2] = {
    {0x0000000000007805ULL, 0x003fde0000015200ULL}, // CS2R R0, SR_GLOBALTIMERLO
    {0x0000000000027919ULL, 0x0032240000002500ULL}, // S2R R2, SR_CTAID.X
    {0x0000000000037919ULL, 0x0032240000002600ULL}, // S2R R3, SR_CTAID.Y
    {0x0000000000047919ULL, 0x0032240000002700ULL}, // S2R R4, SR_CTAID.Z
    {0x0000000302057212ULL, 0x003fde00078efcffULL}, // LOP3.LUT R5, R2, R3, RZ, 0xfc
    {0x0000000405057212ULL, 0x003fde00078efcffULL}, // LOP3.LUT R5, R5, R4, RZ, 0xfc
    {0x000000000500780cULL, 0x003fde0003f04270ULL}, // ISETP.GT.AND P0, PT, R5, 0, PT
    {0x0006180100000b4aULL, 0x003fe40003800000ULL}, // @P0 JMP.U c[0x0][0x1860]
    {0x0000000000027919ULL, 0x0032240000002000ULL}, // S2R R2, SR_TID
    {0x000000000200780cULL, 0x003fde0003f02270ULL}, // ISETP.EQ.AND P0, PT, R2, 0, PT
    {0x00062000ff020b82ULL, 0x0032240000000a00ULL}, // @P0 LDC.64 R2, c[0x0][0x1880]
    {0x0000000002000386ULL, 0x0033e40000100b00ULL}, // @P0 STG.E.64 [R2], R0
    {0x0006180000007b4aULL, 0x003fe40003800000ULL}, // JMP c[0x0][0x1860]
    {0xfffffff000007947ULL, 0x000fc0000383ffffULL}, // BRA self
    {0x0000000000007918ULL, 0x000fc00000000000ULL}, {0x0000000000007918ULL, 0x000fc00000000000ULL},
    {0x0000000000007918ULL, 0x000fc00000000000ULL}, {0x0000000000007918ULL, 0x000fc00000000000ULL},
    {0x0000000000007918ULL, 0x000fc00000000000ULL}, {0x0000000000007918ULL, 0x000fc00000000000ULL},
    {0x0000000000007918ULL, 0x000fc00000000000ULL}, {0x0000000000007918ULL, 0x000fc00000000000ULL},
    {0x0000000000007918ULL, 0x000fc00000000000ULL}, {0x0000000000007918ULL, 0x000fc00000000000ULL},
};

// SM 7.x needs the explicit SYS store scope. Checked as raw 128-bit
// instructions on both sm_70 and sm_75. CB0 layout follows the v3 ABI.
static const uint64_t qmd_code_sm70_75[24][2] = {
    {0x0000000000007805ULL, 0x003fde0000015200ULL}, // CS2R R0, SR_GLOBALTIMERLO
    {0x0000000000027919ULL, 0x0032240000002500ULL}, // S2R R2, SR_CTAID.X
    {0x0000000000037919ULL, 0x0032240000002600ULL}, // S2R R3, SR_CTAID.Y
    {0x0000000000047919ULL, 0x0032240000002700ULL}, // S2R R4, SR_CTAID.Z
    {0x0000000302057212ULL, 0x003fde00078efcffULL}, // LOP3.LUT R5, R2, R3, RZ, 0xfc
    {0x0000000405057212ULL, 0x003fde00078efcffULL}, // LOP3.LUT R5, R5, R4, RZ, 0xfc
    {0x000000000500780cULL, 0x003fde0003f04270ULL}, // ISETP.GT.AND P0, PT, R5, 0, PT
    {0x0006180100000b4aULL, 0x003fe40003800000ULL}, // @P0 JMP.U c[0x0][0x1860]
    {0x0000000000027919ULL, 0x0032240000002000ULL}, // S2R R2, SR_TID
    {0x000000000200780cULL, 0x003fde0003f02270ULL}, // ISETP.EQ.AND P0, PT, R2, 0, PT
    {0x00062000ff020b82ULL, 0x0032240000000a00ULL}, // @P0 LDC.64 R2, c[0x0][0x1880]
    {0x0000000002000386ULL, 0x0033e4000010eb00ULL}, // @P0 STG.E.64.SYS [R2], R0
    {0x0006180000007b4aULL, 0x003fe40003800000ULL}, // JMP c[0x0][0x1860]
    {0xfffffff000007947ULL, 0x000fc0000383ffffULL}, // BRA self
    {0x0000000000007918ULL, 0x000fc00000000000ULL}, {0x0000000000007918ULL, 0x000fc00000000000ULL},
    {0x0000000000007918ULL, 0x000fc00000000000ULL}, {0x0000000000007918ULL, 0x000fc00000000000ULL},
    {0x0000000000007918ULL, 0x000fc00000000000ULL}, {0x0000000000007918ULL, 0x000fc00000000000ULL},
    {0x0000000000007918ULL, 0x000fc00000000000ULL}, {0x0000000000007918ULL, 0x000fc00000000000ULL},
    {0x0000000000007918ULL, 0x000fc00000000000ULL}, {0x0000000000007918ULL, 0x000fc00000000000ULL},
};

static size_t qmd_build_cubin(uint32_t arch, uint8_t *out, size_t cap) {
    uint16_t sm_code = 0;
    uint32_t e_flags = 0;
    const void *code = NULL;
    if (arch == 1) {
        sm_code = 0x78; e_flags = 0x06007804u; code = qmd_code_sm100_120;
    } else if (arch == 2) {
        sm_code = 0x64; e_flags = 0x06006404u; code = qmd_code_sm100_120;
    } else if (arch == 3) {
        sm_code = 0x5a; e_flags = 0x06005a04u; code = qmd_code_sm90;
    } else if (arch == 4) {
        sm_code = 0x59; e_flags = 0x05005904u; code = qmd_code_sm80_89;
    } else if (arch == 5) {
        sm_code = 0x50; e_flags = 0x05005004u; code = qmd_code_sm80_89;
    } else if (arch == 6) {
        sm_code = 0x46; e_flags = 0x05004604u; code = qmd_code_sm70_75;
    } else {
        return 0;
    }
    static const char shstr[] =
        "\0.symtab\0.shstrtab\0.strtab\0.text.rupti_start_stamp\0.nv.compat\0.note.nv.cuinfo\0.note.nv.tkinfo";
    static const char strt[] =
        "\0.rupti_start_stamp_end\0.text.rupti_start_stamp\0rupti_start_stamp";
    static const uint8_t compat[4] = {2, 9, 0, 0};
    uint8_t cuinfo[32] = {
        0x0c,0x00,0x00,0x00, 0x08,0x00,0x00,0x00, 0xe8,0x03,0x00,0x00,
        'N','V','I','D','I','A',' ','C','o','r','p',0x00,
        0x02,0x00, (uint8_t)sm_code, (uint8_t)(sm_code >> 8), 0x83,0x00, 0x00,0x00,
    };
    static const uint8_t tkinfo[64] = {
        0x0c,0x00,0x00,0x00, 0x28,0x00,0x00,0x00, 0xd0,0x07,0x00,0x00,
        'N','V','I','D','I','A',' ','C','o','r','p',0x00,
        0x02,0x00,0x00,0x00, 0x00,0x00,0x00,0x00,
        0x01,0x00,0x00,0x00, 0x07,0x00,0x00,0x00, 0x0b,0x00,0x00,0x00, 0x0f,0x00,0x00,0x00,
        0x00,'r','u','p','t','i',0x00,'1','.','0',0x00,'0','.','1',0x00,0x00,
    };
    const size_t code_sz = 384;
    const size_t shdr_off = 64;
    const size_t off_sym = 64 + 8 * 64;
    const size_t off_shstr = off_sym + 8 * 24;
    const size_t off_str = (off_shstr + sizeof(shstr) + 7) & ~(size_t)7;
    const size_t off_text = (off_str + sizeof(strt) + 63) & ~(size_t)63;
    const size_t off_comp = off_text + code_sz;
    const size_t off_cu = off_comp + sizeof(compat);
    const size_t off_tk = off_cu + sizeof(cuinfo);
    const size_t total = off_tk + sizeof(tkinfo);
    if (total > cap) {
        return 0;
    }
    memset(out, 0, total);
    static const uint8_t ident[16] = {0x7f, 'E', 'L', 'F', 2, 1, 1, 0x41, 8};
    memcpy(out, ident, 16);
    uint16_t e_type = 1, e_mach = 190, e_ehsz = 64, e_shent = 64, e_shnum = 8, e_shstr = 2;
    uint32_t e_ver = 1;
    uint64_t e_shoff = shdr_off;
    memcpy(out + 16, &e_type, 2);
    memcpy(out + 18, &e_mach, 2);
    memcpy(out + 20, &e_ver, 4);
    memcpy(out + 40, &e_shoff, 8);
    memcpy(out + 48, &e_flags, 4);
    memcpy(out + 52, &e_ehsz, 2);
    memcpy(out + 58, &e_shent, 2);
    memcpy(out + 60, &e_shnum, 2);
    memcpy(out + 62, &e_shstr, 2);
    struct {
        uint32_t name, type;
        uint64_t flags, addr, off, sz;
        uint32_t link, info;
        uint64_t align, entsz;
    } sh[8] = {
        {0},
        {1, 2, 0, 0, off_sym, 8 * 24, 3, 8, 4, 24},
        {9, 3, 0, 0, off_shstr, sizeof(shstr), 0, 0, 0, 1},
        {19, 3, 0, 0, off_str, sizeof(strt), 0, 0, 0, 1},
        {27, 1, 6, 0, off_text, code_sz, 1, (6u << 24) | 7u, 64, 0},
        {51, 0x70000086u, 0, 0, off_comp, sizeof(compat), 0, 0, 4, 0},
        {62, 7, 0x01000000ULL, 0, off_cu, sizeof(cuinfo), 7, 5, 4, 0},
        {78, 7, 0x02000000ULL, 0, off_tk, sizeof(tkinfo), 0, 0, 4, 0},
    };
    struct {
        uint32_t name;
        uint8_t info, other;
        uint16_t shndx;
        uint64_t val, sz;
    } syms[8] = {
        {0},
        {0, 0x03, 0, 4, 0, 0},
        {0, 0x03, 0, 5, 0, 0},
        {0, 0x03, 0, 6, 0, 0},
        {0, 0x03, 0, 7, 0, 0},
        {1, 0x00, 0, 4, code_sz, 0},
        {24, 0x00, 0, 4, 0, 0},
        {48, 0x02, 0, 4, 0, code_sz},
    };
    memcpy(out + shdr_off, sh, sizeof(sh));
    memcpy(out + off_sym, syms, sizeof(syms));
    memcpy(out + off_shstr, shstr, sizeof(shstr));
    memcpy(out + off_str, strt, sizeof(strt));
    memcpy(out + off_text, code, code_sz);
    memcpy(out + off_comp, compat, sizeof(compat));
    memcpy(out + off_cu, cuinfo, sizeof(cuinfo));
    memcpy(out + off_tk, tkinfo, sizeof(tkinfo));
    return total;
}

static void qmd_init_ring(HwCtxRing *r, void *ctx) {
    if (!LOAD(etbl_qmd_ready) || !ctx || r->tramp_tried) {
        return;
    }
    r->tramp_tried = true;
    static _Atomic(void *) fn_attr;
    int (*dev_attr)(int *, int, int) = load_symbol(&fn_attr, "cuDeviceGetAttribute", DRIVER);
    int major = 0, minor = 0;
    if (!dev_attr || dev_attr(&major, 75, r->dev) != 0 || dev_attr(&minor, 76, r->dev) != 0) {
        return;
    }
    uint32_t arch = hw_qmd_arch((uint32_t)major, (uint32_t)minor);
    // Release 1 in QMD 2/3 carries only forty address bits. Never truncate a
    // host mapping. Leaving tramp_va clear selects the PTX path at instantiate.
    if (!arch || !r->gpu_va || (r->gpu_va & 15) ||
        (arch >= 4 && r->gpu_va > (UINT64_C(1) << 40) - HW_RING_CAP * sizeof(HwStampSlot)) ||
        ((EtblCbl72Fn)etbl_cbl[72])(ctx, 1)) {
        return;
    }
    while (atomic_exchange_explicit(&etbl_qmd_build_lock, true, memory_order_acquire)) {
    }
    size_t sz = qmd_build_cubin(arch, etbl_qmd_cubin_buf, sizeof(etbl_qmd_cubin_buf));
    void *mod = NULL, *fn = NULL;
    uint64_t va = 0;
    if (sz && ((EtblModLoadFn)etbl_mod[28])(ctx, &mod, etbl_qmd_cubin_buf, 0, 0, 0) == 0 &&
        ((EtblModGetFuncFn)etbl_mod[6])(ctx, mod, "rupti_start_stamp", &fn) == 0 &&
        ((EtblModGetCodeVaFn)etbl_mod[39])(fn, &va) == 0 && va && !(va & 15) &&
        va < (UINT64_C(1) << (arch >= 4 ? 49 : 57))) {
        r->tramp_mod = mod;
        r->tramp_va = va;
    }
    atomic_store_explicit(&etbl_qmd_build_lock, false, memory_order_release);
}

static bool qmd_legacy(uint16_t v) {
    return v == 2 || v == 0x202 || v == 0x302 || v == 3;
}

extern void hw_qmd_extract_dims(bool, const uint32_t *, const uint32_t *, Dimensions *, Dimensions *);

static uint32_t qmd_clamp(uint32_t v, uint32_t hi) {
    return v == 0 ? 1u : (v > hi ? hi : v);
}

static void qmd_clamp_dims(Dimensions *grid, Dimensions *block) {
    grid->x = qmd_clamp(grid->x, 0x7fffffffu);
    grid->y = qmd_clamp(grid->y, 65535u);
    grid->z = qmd_clamp(grid->z, 65535u);
    uint32_t bx = qmd_clamp(block->x, 1024u);
    uint32_t by = qmd_clamp(block->y, 1024u / bx);
    uint32_t max_z = 1024u / (bx * by);
    uint32_t bz = qmd_clamp(block->z, max_z < 64u ? max_z : 64u);
    *block = (Dimensions){bx, by, bz};
}

static inline size_t qmd_orig_hash(const uint8_t *qmd_cpu) {
    uintptr_t h = ((uintptr_t)qmd_cpu >> 8) ^ ((uintptr_t)qmd_cpu >> 19);
    return (size_t)(h & (QMD_ORIG_CAP - 1));
}

static bool qmd_orig_begin_patch(HwCtxRing *r, const uint8_t *qmd_cpu, uint64_t qmd_va,
                                 uint16_t ver, uint64_t tramp_va, uint32_t p_lo, uint32_t p_hi,
                                 uint16_t prog_off, uint16_t rel_off, uint16_t ctrl_off,
                                 uint32_t *plo_out, uint32_t *phi_out, uint32_t *rlo_out,
                                 uint32_t *rhi_out, uint32_t *ctrl_out, bool *was_active_out) {
    *was_active_out = false;
    for (;;) {
        while (atomic_exchange_explicit(&r->qmd_lock, true, memory_order_acquire)) {
            sched_yield();
        }
        uint32_t plo = 0, phi = 0, rlo = 0, rhi = 0, ctrl = 0;
        memcpy(&plo, qmd_cpu + prog_off, 4);
        memcpy(&phi, qmd_cpu + prog_off + 4, 4);
        memcpy(&rlo, qmd_cpu + rel_off, 4);
        memcpy(&rhi, qmd_cpu + rel_off + 4, 4);
        if (ctrl_off) memcpy(&ctrl, qmd_cpu + ctrl_off, 4);
        bool prog_dirty = plo != p_lo || phi != p_hi;
        uint64_t orig_pc = prog_dirty ? hw_qmd_decode_prog(ver, plo, phi) : 0;
        bool record_orig = prog_dirty && orig_pc != tramp_va;
        if (!r->qmd_orig) {
            if (!record_orig) {
                *plo_out = plo; *phi_out = phi; *rlo_out = rlo; *rhi_out = rhi; *ctrl_out = ctrl;
                atomic_store_explicit(&r->qmd_lock, false, memory_order_release);
                return true;
            }
            void *p = mmap(NULL, QMD_ORIG_CAP * sizeof(QmdOrig), PROT_READ | PROT_WRITE,
                           MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
            if (p == MAP_FAILED) {
                atomic_store_explicit(&r->qmd_lock, false, memory_order_release);
                return false;
            }
            r->qmd_orig = (QmdOrig *)p;
        }
        size_t start = qmd_orig_hash(qmd_cpu);
        size_t free_idx = QMD_ORIG_CAP;
        bool retry = false;
        for (size_t step = 0; step < QMD_ORIG_CAP; ++step) {
            size_t i = (start + step) & (QMD_ORIG_CAP - 1);
            QmdOrig *e = &r->qmd_orig[i];
            if (e->qmd_cpu == qmd_cpu) {
                if (e->busy) {
                    retry = true;
                    break;
                }
                bool was_active = e->active;
                *was_active_out = was_active;
                if (record_orig) {
                    uint32_t next_seq = e->seq + 1;
                    *e = (QmdOrig){
                        .qmd_cpu = qmd_cpu, .qmd_va = qmd_va,
                        .orig_plo = plo, .orig_phi = phi,
                        .orig_rlo = rlo, .orig_rhi = rhi, .orig_ctrl = ctrl,
                        .seq = next_seq,
                        .prog_off = prog_off, .rel_off = rel_off, .ctrl_off = ctrl_off,
                        .active = true, .busy = true,
                    };
                } else {
                    e->seq += 1;
                    e->active = true;
                    e->busy = true;
                }
                if (!was_active) {
                    atomic_fetch_add_explicit(&r->qmd_live, 1, memory_order_release);
                    atomic_fetch_add_explicit(&qmd_patched_live, 1, memory_order_release);
                }
                *plo_out = plo; *phi_out = phi; *rlo_out = rlo; *rhi_out = rhi; *ctrl_out = ctrl;
                atomic_store_explicit(&r->qmd_lock, false, memory_order_release);
                return true;
            }
            if (!e->active && !e->busy && free_idx == QMD_ORIG_CAP) {
                free_idx = i;
            }
            if (!e->qmd_cpu) {
                break;
            }
        }
        if (retry) {
            atomic_store_explicit(&r->qmd_lock, false, memory_order_release);
            sched_yield();
            continue;
        }
        if (!record_orig) {
            *plo_out = plo; *phi_out = phi; *rlo_out = rlo; *rhi_out = rhi; *ctrl_out = ctrl;
            atomic_store_explicit(&r->qmd_lock, false, memory_order_release);
            return true;
        }
        if (free_idx == QMD_ORIG_CAP) {
            atomic_store_explicit(&r->qmd_lock, false, memory_order_release);
            return false;
        }
        uint32_t prev_seq = r->qmd_orig[free_idx].seq;
        r->qmd_orig[free_idx] = (QmdOrig){
            .qmd_cpu = qmd_cpu, .qmd_va = qmd_va,
            .orig_plo = plo, .orig_phi = phi,
            .orig_rlo = rlo, .orig_rhi = rhi, .orig_ctrl = ctrl,
            .seq = prev_seq + 1,
            .prog_off = prog_off, .rel_off = rel_off, .ctrl_off = ctrl_off,
            .active = true, .busy = true,
        };
        atomic_fetch_add_explicit(&r->qmd_live, 1, memory_order_release);
        atomic_fetch_add_explicit(&qmd_patched_live, 1, memory_order_release);
        *plo_out = plo; *phi_out = phi; *rlo_out = rlo; *rhi_out = rhi; *ctrl_out = ctrl;
        atomic_store_explicit(&r->qmd_lock, false, memory_order_release);
        return true;
    }
}

static void qmd_orig_end_patch(HwCtxRing *r, const uint8_t *qmd_cpu, bool ok, bool was_active) {
    while (atomic_exchange_explicit(&r->qmd_lock, true, memory_order_acquire)) {
        sched_yield();
    }
    if (r->qmd_orig) {
        size_t start = qmd_orig_hash(qmd_cpu);
        for (size_t step = 0; step < QMD_ORIG_CAP; ++step) {
            size_t i = (start + step) & (QMD_ORIG_CAP - 1);
            QmdOrig *e = &r->qmd_orig[i];
            if (e->qmd_cpu == qmd_cpu) {
                e->busy = false;
                if (!ok && !was_active && e->active) {
                    e->active = false;
                    atomic_fetch_sub_explicit(&r->qmd_live, 1, memory_order_release);
                    atomic_fetch_sub_explicit(&qmd_patched_live, 1, memory_order_release);
                }
                break;
            }
            if (!e->qmd_cpu) {
                break;
            }
        }
    }
    atomic_store_explicit(&r->qmd_lock, false, memory_order_release);
}

static void qmd_disarm_if_patched(HwCtxRing *r, void *ctx, void **pb, uint8_t *qmd_cpu,
                                  uint64_t qmd_va, bool in_place_only, EtblTls *tls) {
    if (!atomic_load_explicit(&r->qmd_live, memory_order_acquire)) {
        return;
    }
    QmdOrig saved = {0};
    bool found = false;
    for (;;) {
        bool retry = false;
        while (atomic_exchange_explicit(&r->qmd_lock, true, memory_order_acquire)) {
            sched_yield();
        }
        if (r->qmd_orig) {
            size_t start = qmd_orig_hash(qmd_cpu);
            for (size_t step = 0; step < QMD_ORIG_CAP; ++step) {
                size_t i = (start + step) & (QMD_ORIG_CAP - 1);
                QmdOrig *e = &r->qmd_orig[i];
                if (e->qmd_cpu == qmd_cpu) {
                    if (e->busy) {
                        retry = true;
                    } else if (e->active) {
                        e->busy = true;
                        saved = *e;
                        found = true;
                    }
                    break;
                }
                if (!e->qmd_cpu) {
                    break;
                }
            }
        }
        atomic_store_explicit(&r->qmd_lock, false, memory_order_release);
        if (retry) {
            sched_yield();
            continue;
        }
        break;
    }
    if (!found) {
        return;
    }
    uint32_t orig_prog[2] = {saved.orig_plo, saved.orig_phi};
    uint32_t orig_rel[2] = {saved.orig_rlo, saved.orig_rhi};
    int err = 0;
    if (!in_place_only) {
        EtblT304WriteFn wr = (EtblT304WriteFn)etbl_304[3];
        tls->in_alloc = true;
        err = wr(ctx, pb, qmd_va + saved.prog_off, orig_prog, 8, 0);
        if (!err) err = wr(ctx, pb, qmd_va + saved.rel_off, orig_rel, 8, 0);
        if (!err && saved.ctrl_off)
            err = wr(ctx, pb, qmd_va + saved.ctrl_off, &saved.orig_ctrl, 4, 0);
        tls->in_alloc = false;
    }
    if (!err) {
        memcpy(qmd_cpu + saved.prog_off, orig_prog, 8);
        memcpy(qmd_cpu + saved.rel_off, orig_rel, 8);
        if (saved.ctrl_off) {
            memcpy(qmd_cpu + saved.ctrl_off, &saved.orig_ctrl, 4);
        }
    }
    while (atomic_exchange_explicit(&r->qmd_lock, true, memory_order_acquire)) {
        sched_yield();
    }
    if (r->qmd_orig) {
        size_t start = qmd_orig_hash(qmd_cpu);
        for (size_t step = 0; step < QMD_ORIG_CAP; ++step) {
            size_t i = (start + step) & (QMD_ORIG_CAP - 1);
            QmdOrig *e = &r->qmd_orig[i];
            if (e->qmd_cpu == qmd_cpu) {
                e->busy = false;
                if (hw_qmd_disarm_can_clear(e->active, saved.seq, e->seq, err)) {
                    e->active = false;
                    atomic_fetch_sub_explicit(&r->qmd_live, 1, memory_order_release);
                    atomic_fetch_sub_explicit(&qmd_patched_live, 1, memory_order_release);
                }
                break;
            }
            if (!e->qmd_cpu) {
                break;
            }
        }
    }
    atomic_store_explicit(&r->qmd_lock, false, memory_order_release);
    if (!err) {
        atomic_fetch_add_explicit(&qmd_cache_gen, 1, memory_order_release);
    }
}

static void qmd_on_graph_kernel(const uint64_t *w, EtblTls *tls) {
    void *strm = (void *)w[8];
    if (!LOAD(etbl_qmd_ready) || tls->in_graph_replay ||
        (!tls->in_graph_qmd && etbl_stream_capturing(strm))) {
        return;
    }
    void *ctx = (void *)w[1];
    uint8_t *qmd_cpu = (uint8_t *)w[4];
    uint64_t qmd_va = w[5];
    uint16_t ver = (uint16_t)(w[6] & 0xffffu);
    void **pb = (void **)w[7];
    if (!ctx || !qmd_cpu || !qmd_va || !etbl_valid_pb(pb) || !strm) {
        return;
    }
    const uint8_t *raw = (const uint8_t *)w;
    bool in_place_only = (raw[0x32] != 0) && (raw[0x33] != 0);
    int ridx = etbl_acquire_ring(ctx);
    if (ridx < 0) {
        return;
    }
    uint32_t kkind;
    if (tls->in_graph_qmd && tls->g_qmd_ring == ridx) {
        kkind = tls->g_qmd_kind;
    } else {
        uint64_t mask = etbl_fast_mask(ctx);
        kkind = (mask & ACTIVITY_BIT(10)) ? 10 : ((mask & ACTIVITY_BIT(3)) ? 3 : 0);
    }
    HwCtxRing *r = &hw_rings[ridx];
    if (!kkind) {
        qmd_disarm_if_patched(r, ctx, pb, qmd_cpu, qmd_va, in_place_only, tls);
        etbl_release_ring(ridx);
        return;
    }
    uint64_t tramp_va = r->tramp_va;
    if (!tramp_va) {
        etbl_release_ring(ridx);
        return;
    }
    bool legacy = qmd_legacy(ver);
    if (!legacy && ver != 4 && ver != 0x104 && ver != 5) {
        etbl_release_ring(ridx);
        return;
    }
    uint64_t cb0;
    memcpy(&cb0, qmd_cpu + (legacy ? 0x80 : ver == 5 ? 0xa8 : 0xc0), 8);
    const uint8_t *grid = qmd_cpu + (legacy ? 0x30 : ver == 5 ? 0x9c : 0x80);
    const uint8_t *block = qmd_cpu + (legacy ? 0x48 : ver == 5 ? 0x88 : 0x90);
    QmdNodeCache *table = qmd_get_cache(tls);
    uintptr_t ck = ((uintptr_t)qmd_cpu >> 8) ^ ((uintptr_t)qmd_cpu >> 17);
    QmdNodeCache local;
    QmdNodeCache *nc = table ? &table[ck & (QMD_NODE_CACHE_CAP - 1)] : &local;
    uint64_t gen = atomic_load_explicit(&qmd_cache_gen, memory_order_acquire);
    bool hit = table && nc->qmd_cpu == qmd_cpu && nc->generation == gen &&
               nc->fn == (void *)w[3] && nc->ver == ver && nc->tramp_va == tramp_va &&
               nc->cb0 == cb0 && nc->tpl.kind == kkind && nc->tpl.context == r->ctx_uid &&
               nc->tpl.device == (uint32_t)r->dev &&
               !memcmp(nc->grid, grid, 12) && !memcmp(nc->block, block, 8);
    if (!__builtin_expect(hit, 1)) {
        uint64_t va = hw_qmd_cb0_va(ver, (uint32_t)cb0, cb0 >> 32);
        uint64_t off = hw_qmd_cb0_ts_offset(ver);
        uint64_t pc_off = hw_qmd_cb0_pc_offset(ver);
        if (!va || !off || !pc_off) {
            etbl_release_ring(ridx);
            return;
        }
        tls->in_alloc = true;
        Symbol *symbol = kernel_symbol((void *)w[3], 1, NULL);
        tls->in_alloc = false;
        uint32_t bytes = symbol ? symbol->resources.shared : 0;
        *nc = (QmdNodeCache){
            .qmd_cpu = qmd_cpu, .fn = (void *)w[3], .generation = gen,
            .tramp_va = tramp_va, .cb0 = cb0, .ts_ptr = va + off, .pc_ptr = va + pc_off, .ver = ver,
            .prog_off = legacy ? 0xc0 : ver == 5 ? 0x80 : 0x98,
            .rel_off = legacy ? (ver == 3 ? 0x70 : 0x68) : 0x60,
            .ctrl_off = legacy ? (ver == 3 ? 0 : 0x10) : ver == 5 ? 0x24 : 0x28,
            .tpl = {.kind = kkind, .device = (uint32_t)r->dev, .context = r->ctx_uid,
                    .name = symbol ? symbol->name : "<unknown>", .detail = bytes},
        };
        memcpy(nc->grid, grid, 12);
        memcpy(nc->block, block, 8);
        hw_qmd_extract_dims(legacy, nc->grid, nc->block, &nc->tpl.grid, &nc->tpl.block);
        qmd_clamp_dims(&nc->tpl.grid, &nc->tpl.block);
    }
    unsigned prog_off = nc->prog_off, rel_off = nc->rel_off, ctrl_off = nc->ctrl_off;
    uint32_t plo, phi, rlo, rhi, ctrl = 0;
    memcpy(&plo, qmd_cpu + prog_off, 4);
    memcpy(&phi, qmd_cpu + prog_off + 4, 4);
    memcpy(&rlo, qmd_cpu + rel_off, 4);
    memcpy(&rhi, qmd_cpu + rel_off + 4, 4);
    if (ctrl_off)
        memcpy(&ctrl, qmd_cpu + ctrl_off, 4);
    uint64_t ring_bytes = (uint64_t)HW_RING_CAP * sizeof(HwStampSlot);
    if (!hw_qmd_can_patch_rel0(ver, r->gpu_va, ring_bytes, rlo, rhi, ctrl)) {
        etbl_release_ring(ridx);
        return;
    }
    if (!hit || (phi != nc->p_hi && phi != nc->source_hi)) {
        if (!hw_qmd_patch_prog(ver, tramp_va, phi, &nc->p_lo, &nc->p_hi)) {
            nc->qmd_cpu = NULL;
            etbl_release_ring(ridx);
            return;
        }
        nc->source_hi = phi;
    }
    bool was_active = false;
    if (!qmd_orig_begin_patch(r, qmd_cpu, qmd_va, ver, tramp_va, nc->p_lo, nc->p_hi,
                              (uint16_t)prog_off, (uint16_t)rel_off, (uint16_t)ctrl_off,
                              &plo, &phi, &rlo, &rhi, &ctrl, &was_active)) {
        etbl_release_ring(ridx);
        return;
    }
    bool prog_dirty = plo != nc->p_lo || phi != nc->p_hi;
    uint64_t orig_pc = prog_dirty ? hw_qmd_decode_prog(ver, plo, phi) : 0;
    uint32_t slot;
    if (etbl_reserve_slot(r, (size_t)ridx, &slot)) {
        qmd_orig_end_patch(r, qmd_cpu, false, was_active);
        etbl_release_ring(ridx);
        return;
    }
    QmdSlot patch;
    if (!hw_qmd_prepare_slot(ver, r->gpu_va, slot, rhi, ctrl, &patch)) {
        atomic_store_explicit(&r->state[slot], HW_ST_ABORT, memory_order_release);
        qmd_orig_end_patch(r, qmd_cpu, false, was_active);
        etbl_release_ring(ridx);
        return;
    }
    bool write_pc = prog_dirty && orig_pc && orig_pc != tramp_va;
    bool ctrl_dirty = ctrl_off && ctrl != patch.ctrl;
    EtblT304WriteFn wr = (EtblT304WriteFn)etbl_304[3];
    tls->in_alloc = true;
    int e = wr(ctx, pb, nc->ts_ptr, &patch.begin, 8, 0);
    if (!e && write_pc) e = wr(ctx, pb, nc->pc_ptr, &orig_pc, 8, 0);
    // Publish the new PC last. Failed writes must not poison the CPU image.
    if (!in_place_only) {
        if (!e) e = wr(ctx, pb, qmd_va + rel_off, &patch.lo, 8, 0);
        if (!e && ctrl_dirty) e = wr(ctx, pb, qmd_va + ctrl_off, &patch.ctrl, 4, 0);
        if (!e && prog_dirty) e = wr(ctx, pb, qmd_va + prog_off, &nc->p_lo, 8, 0);
    }
    tls->in_alloc = false;
    if (e) {
        atomic_store_explicit(&r->state[slot], HW_ST_ABORT, memory_order_release);
        qmd_orig_end_patch(r, qmd_cpu, false, was_active);
        etbl_release_ring(ridx);
        return;
    }
    memcpy(qmd_cpu + rel_off, &patch.lo, 8);
    if (ctrl_dirty) memcpy(qmd_cpu + ctrl_off, &patch.ctrl, 4);
    if (prog_dirty) memcpy(qmd_cpu + prog_off, &nc->p_lo, 8);
    qmd_orig_end_patch(r, qmd_cpu, true, was_active);
    uint32_t cid = tls->depth
                       ? tls->corr_id
                       : (atomic_fetch_add_explicit(&next_id, 1, memory_order_relaxed) + 1);
    uint32_t ordinal = tls->in_graph_qmd ? ++tls->g_node_seq : 0;
    Graph *g = tls->g_launch_slot;
    if (g && g->count) {
        // A repeated descriptor can reuse its captured identity only at the
        // same ordinal, and never if a reordered peer already claimed it.
        uint32_t i = nc->index;
        if (__builtin_expect(nc->owner == g && nc->ordinal == ordinal && i < g->count &&
                !(tls->matched[i / 64] & (UINT64_C(1) << (i % 64))), 1)) {
            tls->matched[i / 64] |= UINT64_C(1) << (i % 64);
        } else {
            const Work *node = etbl_graph_node(tls, &nc->tpl, w[3]);
            nc->owner = node ? g : NULL;
            nc->ordinal = ordinal;
            nc->index = node ? (uint32_t)(node - g->nodes) : 0;
            nc->tpl.dynamic = node ? node->dynamic : 0;
            nc->tpl.stream = node ? node->stream : 0;
            nc->tpl.graph = node ? node->graph : 0;
            nc->tpl.node = node ? node->node : 0;
        }
    } else if (nc->owner) {
        nc->owner = NULL;
        nc->tpl.dynamic = nc->tpl.stream = nc->tpl.graph = 0;
        nc->tpl.node = 0;
    }
    r->meta[slot] = nc->tpl;
    Work *work = &r->meta[slot];
    work->id = cid;
    if (!work->stream)
        work->stream = tls->in_graph_qmd ? tls->g_launch_work.stream : uid(strm);
    if (!work->graph && tls->in_graph_qmd)
        work->graph = tls->g_launch_work.graph;
    if (!work->node)
        work->node = ordinal;
    atomic_store_explicit(&r->state[slot], HW_ST_QMD, memory_order_release);
    etbl_release_ring(ridx);
}
