#!/usr/bin/env python3
"""Check the wire contract against pinned vendor declarations and release ELF files."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import urllib.request

ROOT = Path(__file__).resolve().parents[2]
CACHE = ROOT / "target" / "vendor-headers"
LOCK = json.loads(Path(__file__).with_name("headers.json").read_text())


def header(path, item):
    dest = CACHE / path
    if dest.is_file():
        data = dest.read_bytes()
    else:
        with urllib.request.urlopen(item["url"], timeout=90) as req:
            data = req.read()
    if hashlib.sha256(data).hexdigest() != item["sha256"]:
        raise ValueError(f"header digest mismatch: {path}")
    dest.parent.mkdir(exist_ok=True, parents=True)
    dest.write_bytes(data)
    return data.decode()


def check(value, expected, label):
    if value != expected:
        raise ValueError(f"{label}: {value} != {expected}")


def adapters():
    # Source correspondence only. These checks do not establish instruction lowering.
    def compact(path):
        return re.sub(r",(?=\))", "", re.sub(r"\s+", "", (ROOT / path).read_text()))

    cupti_rs = "".join(compact(p) for p in (
        "cupti/src/runtime/state.rs", "cupti/src/runtime/buffers.rs", "cupti/src/runtime/loader.rs",
        "cupti/src/runtime/dispatch.rs", "cupti/src/runtime/api.rs",
    ))
    methods = set(re.findall(r"USERS\.(\w+)\(", cupti_rs))
    check(
        methods,
        {"load", "compare_exchange_weak", "fetch_sub", "fetch_and", "fetch_or"},
        "unexpected USERS atomic methods",
    )
    calls = set(re.findall(r"USERS\.(?:load|compare_exchange_weak|fetch_sub|fetch_and|fetch_or)\([^;]*?Ordering::\w+\)", cupti_rs))
    expected_calls = {
        "USERS.load(Ordering::Relaxed)",
        "USERS.load(Ordering::Acquire)",
        "USERS.compare_exchange_weak(old,next,Ordering::AcqRel,Ordering::Relaxed)",
        "USERS.fetch_sub(ring::gate_operand(FINISH),Ordering::Release)",
        "USERS.fetch_and(ring::gate_operand(REOPEN),Ordering::AcqRel)",
        "USERS.fetch_or(ring::gate_operand(SHUTDOWN),Ordering::AcqRel)",
    }
    check(calls, expected_calls, "USERS atomic op set")
    for constant in (
        "constFINISH:u32=0;",
        "constREOPEN:u32=1;",
        "constSHUTDOWN:u32=2;",
        "constEXITING:u32=1u32<<31;",
    ):
        check(cupti_rs.count(constant), 1, constant)
    for statement in (
        "ring::callback_open(USERS.load(Ordering::Acquire),GENERATION.load(Ordering::Relaxed))",
        "ifletSome(cb)=c.callback{ifstate::can_call()",
        "ifcur_sub.is_some_and(|cur|curasusize==cbasusize)&&state::can_call()",
        "if!data.is_null()&&state::can_call(){ifletSome(cb)=done",
        "ifletOk(Some(pair))=state::callbacks(){if!state::can_call(){return;}unsafe{(*buffer).done=Some(pair.complete);(pair.request)(",
        "letnext=ring::gate(old,close,GENERATION.load(Ordering::Relaxed));ifnext==old{returnfalse;}",
        "letmarker_ok=install_fork_marker();"
        "letatfork_ok=unsafe{pthread_atfork(None,None,Some(on_fork))}==0;"
        "letregistered=!foreign_pid()&&(marker_ok||atfork_ok);",
        "madvise(page,TLS_PAGE_BYTES,MADV_WIPEONFORK)",
        "if!marker.is_null()&&unsafe{marker.read_volatile()}==0{unsafe{on_fork()};}"
        "GENERATION.load(Ordering::Relaxed)==u32::MAX",
        "if!registered{letg=ring::fork_event(GENERATION.load(Ordering::Relaxed),false,false);",
        "on_fork(){letg=ring::fork_event(GENERATION.load(Ordering::Relaxed),true,true);",
        "letg=ring::fork_gen(GENERATION.load(Ordering::Relaxed),false);",
        "ifinside_or_resolve()||in_fork_child(){returnfalse;}",
    ):
        check(cupti_rs.count(statement), 1, statement)
    profiler = compact("src/ffi/profiler.rs")
    for name, sequence in (
        ("rupti_fecs_pop", ["(*h).get).read_volatile()", "(*h).put).read_volatile()",
                            "profiler_poll_step(snapshot.get,snapshot.put,n)", "fence(core::sync::atomic::Ordering::Acquire)",
                            "data.add(indexasusize).read_volatile()", "r.cmd(0x90cd0102,&mut[next,0])", "fecs::publish(rc,&v)"]),
        ("rupti_report_pop", ["profiler_poll_step(*get,put,n)", "fence(core::sync::atomic::Ordering::Acquire)",
                              "data.add(indexasusize).read_volatile()", "report::publish(", "*get=next"]),
    ):
        body = profiler.split("fn"+name+"(", 1)[1].split("#[no_mangle]", 1)[0]
        positions = [body.index(tok) for tok in sequence]
        check(positions, sorted(positions), name+" access order")


def binary(path):
    def dump(flag):
        return subprocess.check_output(["readelf", "-W", flag, path], text=True)
    needed = re.findall(r"NEEDED.*?\[(.*?)\]", dump("-d"))
    check(needed, ["libc.so.6"], path)
    versions = re.findall(r"GLIBC_([0-9.]+)", dump("-V"))
    if not versions or max(tuple(map(int, v.split("."))) for v in versions) > (2, 34):
        raise ValueError(f"{path}: glibc versions {versions}")
    symbols = dump("--dyn-syms")
    for line in symbols.splitlines():
        fields = line.split()
        if len(fields) < 8 or not fields[0].endswith(":"):
            continue
        name = fields[7].split("@")[0]
        if fields[6] != "UND" and name == "__errno_location":
            raise ValueError(f"exported errno accessor: {path}")
        if name.startswith(("_Z", "__gxx_", "__cxa_throw")):
            raise ValueError(f"unexpected symbol: {line}")

    # Normalize each ELF independently and keep the digest beside that exact build.
    so = Path(path)
    cupti = "cupti" in so.name
    proof = (ROOT / "verification/Rupti/Proofs/Redlines.lean").read_text().splitlines()
    exports = [row.split()[7] for row in symbols.splitlines()
               if len(row.split()) >= 8 and row.split()[4] in ("GLOBAL", "WEAK")
               and row.split()[6] != "UND" and (not cupti or row.split()[7].startswith("cupti"))]
    forbidden = r"(__tls_get_addr|__aarch64_read_tp_dynamic|malloc|calloc|realloc|free|\w*printf(_chk)?|puts|fwrite|write|open(at)?|pthread_mutex_lock|pthread_spin_lock|atexit|__cxa_atexit)"
    imports = [r.split()[7].split("@")[0] for r in symbols.splitlines()
               if len(r.split()) >= 8 and r.split()[6] == "UND"]
    blocked = [name for name in imports if re.fullmatch(forbidden, name)]
    table = dump("-s")
    source = ROOT / ("cupti/src/lib.rs" if cupti else "src/lib.rs")
    facts = [len(exports), needed == ["libc.so.6"], all(tuple(map(int, v.split("."))) <= (2, 34)
             for v in versions), "rupti_unreachable_panic" not in table,
             "#![no_std]" in source.read_text().splitlines(), len(blocked)]
    label = "cuptiFacts" if cupti else "hostFacts"
    declarations = [f"def {label} : Binary := ⟨" + ", ".join(str(v).lower() for v in facts) + "⟩"]
    if cupti:
        tls = all(re.search(r"TLS +LOCAL .* "+name+r"$", table, re.M) for name in ("inside", "in_resolve"))
        tls = tls and "STATIC_TLS" in dump("-d")
        build = (ROOT / "cupti/build.rs").read_text()
        limit = int(re.search(r"-Wframe-larger-than=(\d+).*?-Werror", build)[1])
        declarations.append(f"def shimFacts : Bool × Nat := ({str(tls).lower()}, {limit})")
    for declaration in declarations:
        check(proof.count(declaration), 1, f"{path} verification mismatch {declaration} {blocked}")
    receipt = {"sha256": hashlib.sha256(so.read_bytes()).hexdigest(), "checked": declarations,
               "versions": sorted(set(versions)), "exports": sorted(exports)}
    so.with_name(so.name + ".checked.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(so.name, receipt["sha256"], *declarations)


# Field order here names corresponding Rust fields, including explicit padding.
# The compiler computes each layout independently.
layouts = {
    "NVXXXX_CTRL_XXX_INFO": ("rm_proto::FbInfoEntry", "index data"),
    "NV2080_CTRL_FB_GET_INFO_V2_PARAMS": ("rm_proto::FbInfoV2", "list_size entries"),
    "NV0000_CTRL_GPU_GET_PCI_INFO_PARAMS": ("rm_proto::PciInfo", "id domain bus slot"),
    "NVB0CC_CTRL_CREDIT_POOL_INFO": ("rm_proto::CreditPool", "total id kind"),
    "NVB0CC_CTRL_GET_CHIPLET_HS_CREDIT_POOL": ("rm_proto::CreditPools", "pools count"),
    "NVOS54_PARAMETERS": ("rm_proto::Control", "client object cmd flags params size status"),
    "NVOS21_PARAMETERS": ("rm_proto::Alloc", "client parent object class params len status"),
    "NVOS34_PARAMETERS": ("rm_proto::Unmap", "client device memory linear status flags"),
    "NV2080_CTRL_TIMER_GPU_CPU_TIME_SAMPLE": ("rm_proto::Sample", "cpu gpu"),
    "NV2080_CTRL_TIMER_GET_GPU_CPU_TIME_CORRELATION_INFO_PARAMS": ("rm_proto::Correlation", "clock count samples"),
    "NV2080_CTRL_GPU_REG_OP": ("pma::RegOp", "op kind status quad group subgroup offset hi value mask_hi mask"),
    "NVB0CC_CTRL_ALLOC_PMA_STREAM_PARAMS": ("rm_proto::Stream", "mem off size available base ctx channel va"),
    "NVB0CC_CTRL_PMA_STREAM_UPDATE_GET_PUT_PARAMS": ("rm_proto::Cursor", "consumed update wait available request put channel overflow"),
    "NVB0CC_CTRL_EXEC_REG_OPS_PARAMS": ("rm_proto::Batch", "count mode passed direct ops"),
    "NV_EVENT_BUFFER_HEADER": ("fecs::Header", "get put count dropped var_dropped"),
    "NV_EVENT_BUFFER_ALLOC_PARAMETERS": ("rm_proto::Buffer", "header data size count var bytes threshold notify free sub flags hdr records extra"),
    "NV2080_CTRL_GR_FECS_BIND_EVTBUF_FOR_UID_V2_PARAMS": ("rm_proto::Binding", "buffer size lod filter all reason"),
}


def layouts_check(headers, temp):
    text = re.sub(r"/\*.*?\*/|//[^\n]*", "", headers, flags=re.S)
    declarations = dict((tag, body) for body, tag in re.findall(
        r"typedef struct\s*\w*\s*\{([^{}]+)\}\s*(\w+);", text))
    c = ["#include <stdint.h>", "#include <stddef.h>", "#include <stdio.h>",
         "typedef uint32_t NvHandle,NvU32,NvV32,NVB0CC_REGOPS_MODE,NV2080_CTRL_GR_FECS_BIND_EVTBUF_LOD;",
         "typedef uint8_t NvBool,NvU8; typedef uint16_t NvU16; typedef uint64_t NvU64,NvP64;",
         "#define NV_ALIGN_BYTES(n) __attribute__((aligned(n)))",
         "#define NV_DECLARE_ALIGNED(t,n) t NV_ALIGN_BYTES(n)"]
    for name in ["NV2080_CTRL_FB_INFO_MAX_LIST_SIZE", "NV2080_CTRL_TIMER_GPU_CPU_TIME_MAX_SAMPLES", "NVB0CC_REGOPS_MAX_COUNT",
                 "NVB0CC_MAX_CREDIT_INFO_ENTRIES", "NVB0CC_CREDIT_POOL_MAX_COUNT"]:
        c.append(f"#define {name} {number(text, name)}")
    for tag in ["NVOS64_PARAMETERS", "NV2080_CTRL_MC_GET_ARCH_INFO_PARAMS",
                "NV2080_CTRL_TIMER_GET_TIME_PARAMS", "NVOS00_PARAMETERS", "NVOS33_PARAMETERS",
                "NVB0CC_CTRL_PMA_STREAM_HS_CREDITS_STATUS",
                "NVB0CC_CTRL_PMA_STREAM_HS_CREDITS_INFO",
                "NVB0CC_CTRL_PMA_STREAM_HS_CREDITS_MAPPING_INFO",
                "NVB0CC_CTRL_GET_HS_CREDITS_POOL_MAPPING_PARAMS",
                "NVB0CC_CTRL_HS_CREDITS_PARAMS", "NV_EVENT_BUFFER_RECORD_HEADER",
                "NV_EVENT_BUFFER_FECS_RECORD_V2", *layouts]:
        c.append(f"typedef struct {{ {declarations[tag]} }} {tag};")
        if tag == "NVXXXX_CTRL_XXX_INFO":
            c.append(re.search(r"typedef\s+NVXXXX_CTRL_XXX_INFO\s+NV2080_CTRL_FB_INFO;", text)[0])
        if tag == "NV2080_CTRL_GPU_REG_OP":
            c.append(re.search(r"typedef\s+NV2080_CTRL_GPU_REG_OP\s+NVB0CC_GPU_REG_OP;", text)[0])
    c.append("typedef struct {" + declarations["nv_ioctl_nvos33_parameters_with_fd"] + "} Mapped;")
    c.append('_Static_assert(sizeof(NVOS64_PARAMETERS)==48 && offsetof(NVOS64_PARAMETERS,status)==40,"NVOS64");')
    c.append('_Static_assert(offsetof(NVOS21_PARAMETERS,status)==28,"NVOS21");')
    c.append('_Static_assert(sizeof(NV2080_CTRL_MC_GET_ARCH_INFO_PARAMS)==16,"ARCH");')
    c.append('_Static_assert(sizeof(NV2080_CTRL_TIMER_GET_TIME_PARAMS)==8,"PTIMER");')
    c.extend(["typedef struct { NV_EVENT_BUFFER_RECORD_HEADER h; NV_EVENT_BUFFER_FECS_RECORD_V2 r; } Event;",
              "_Static_assert(sizeof(NVOS00_PARAMETERS)==16,\"NVOS00\");",
              "int main(void) {"])
    rust = ["use std::mem::{size_of,offset_of};", "use rupti::{rm_proto,pma,fecs};", "fn main() {"]
    def compare(tag, module, rust_fields, fields):
        c.append(f'printf("%zu\\n", sizeof({tag}));')
        rust.append(f'println!("{{}}", size_of::<{module}>());')
        for rf, cf in zip(rust_fields.split(), fields, strict=True):
            c.append(f'printf("%zu\\n", offsetof({tag},{cf}));')
            rust.append(f'println!("{{}}", offset_of!({module},{rf}));')
    for i, name in enumerate(["hRoot", "hObjectParent", "hObjectOld", "status"]):
        c.append(f'_Static_assert(offsetof(NVOS00_PARAMETERS,{name}) == {i}*sizeof(uint32_t), "NVOS00.{name}");')
    for tag, (module, rust_fields) in layouts.items():
        body = re.sub(r"NV_ALIGN_BYTES\(8\)|,\s*8\)|\[\w+\]", "", declarations[tag])
        fields = re.findall(r"(\w+)\s*;", body)
        compare(tag, module, rust_fields, fields)
    compare("Mapped", "rm_proto::Map", "client device memory offset len linear status flags fd",
            "params.hClient params.hDevice params.hMemory params.offset params.length params.pLinearAddress params.status params.flags fd".split())
    compare("Event", "fecs::Record", "kind subtype var_data tag vm seq context pid_mig timestamp",
            "h.type h.subtype h.varData r.tag r.vmid r.seqno r.context_id r.pid r.timestamp".split())
    compare("NVB0CC_CTRL_GET_HS_CREDITS_POOL_MAPPING_PARAMS", "rm_proto::CreditMapping",
            "count status index queries", "numQueries statusInfo.status statusInfo.entryIndex queries".split())
    compare("NVB0CC_CTRL_HS_CREDITS_PARAMS", "rm_proto::Credits", "channel count status index entries",
            "pmaChannelIdx numEntries statusInfo.status statusInfo.entryIndex creditInfo".split())
    c.append("}")
    rust.append("}")
    lib = temp / "librupti.rlib"
    subprocess.run(["rustc", "--edition=2021", "--crate-type=rlib", "--crate-name=rupti",
                    "src/lib.rs", "-o", lib], check=True)
    def run(src, suffix, command):
        path = temp / ("compare." + suffix)
        path.write_text("\n".join(src))
        exe = temp / suffix
        subprocess.run([*command, path, "-o", exe], check=True)
        return subprocess.check_output([exe])
    check(run(c, "c", ["cc"]), run(rust,"rs",["rustc","--edition=2021","--extern",f"rupti={lib}"]), "OpenRM layout")


def number(text, key):
    m = re.search(r"(?m)^#define\s+" + key + r"\s+\(?(0[xX][\da-fA-F]+|\d+)[Uu]?\)?", text)
    if not m:
        raise ValueError("missing definition " + key)
    return int(m[1], 0)


def commands(headers):
    src = (ROOT / "src/core/rm_proto.rs").read_text()
    ffi = (ROOT / "src/ffi/profiler.rs").read_text()
    for key, name in [("FB_GET_INFO_V2", "NV2080_CTRL_CMD_FB_GET_INFO_V2"),
                      ("FB_BUS_WIDTH", "NV2080_CTRL_FB_INFO_INDEX_BUS_WIDTH"),
                      ("FB_LTS_COUNT", "NV2080_CTRL_FB_INFO_INDEX_LTS_COUNT")]:
        check(int(re.search(key + r": u32 = (0x\w+)", src)[1], 0), number(headers, name), name)
    names = ["MAXWELL_PROFILER_CONTEXT", "MAXWELL_PROFILER_DEVICE", "NV_EVENT_BUFFER",
             "NV2080_CTRL_CMD_TIMER_GET_TIME", "NV2080_CTRL_CMD_TIMER_GET_GPU_CPU_TIME_CORRELATION_INFO",
             "NV2080_CTRL_CMD_GR_FECS_BIND_EVTBUF_FOR_UID_V2", "NV_EVENT_BUFFER_CTRL_CMD_ENABLE_EVENTS",
             "NV_EVENT_BUFFER_CTRL_CMD_UPDATE_GET"]
    names += ["NVB0CC_CTRL_CMD_" + cmd for cmd in (
        "RESERVE_HWPM_LEGACY RELEASE_HWPM_LEGACY RESERVE_PM_AREA_SMPC RELEASE_PM_AREA_SMPC "
        "ALLOC_PMA_STREAM FREE_PMA_STREAM BIND_PM_RESOURCES UNBIND_PM_RESOURCES "
        "PMA_STREAM_UPDATE_GET_PUT EXEC_REG_OPS RESERVE_PM_AREA_PC_SAMPLER RELEASE_PM_AREA_PC_SAMPLER "
        "GET_TOTAL_HS_CREDITS GET_CHIPLET_HS_CREDIT_POOL GET_HS_CREDITS_MAPPING "
        "SET_HS_CREDITS PERMISSION_QUERY POWER_REQUEST_FEATURES POWER_RELEASE_FEATURES").split()]
    check(number(headers, "NV0080_CTRL_GR_INFO_INDEX_LITTER_NUM_TPC_PER_GPC"), 0x17, "TPC capacity")
    check(number(headers, "NV0080_CTRL_GR_INFO_INDEX_LITTER_NUM_SM_PER_TPC"), 0x20, "SM count")
    names += ["NV2080_CTRL_CMD_GR_GET_INFO", "NV2080_CTRL_CMD_MC_GET_ARCH_INFO", "NV2080_CTRL_CMD_GR_GET_GPC_MASK",
              "NV2080_CTRL_CMD_GR_GET_TPC_MASK"]
    check(number(headers, "NV0000_CTRL_CMD_GPU_GET_ID_INFO_V2"), 0x205, "GPU instance")
    check(number(headers, "NVC6C0_PM_TRIGGER"), 0x140, "compute PM trigger")
    magic = ord(re.search(r"#define\s+NV_IOCTL_MAGIC\s+'(.)'", headers)[1])
    ids = {number(headers, name) for name in names}
    for cmd, size in zip("FREE CONTROL ALLOC MAP_MEMORY UNMAP_MEMORY".split(), [16,32,32,56,32]):
        ids.add(0xc0000000 | (size << 16) | (magic << 8) | number(headers, "NV_ESC_RM_"+cmd))
    check({int(x, 16) for x in re.findall(r"0x(?:b[12]cc|90cd|(?:b0cc|90cd|2080|c0..46)[a-f0-9]{2,4})\b", src+ffi)}, ids, "command and class IDs")
    for label, cmd in zip(["Time","Correlation"], names[3:5]):
        value = number(headers,cmd)
        check(int(re.search(label+r" = (0x\w+)", src)[1],0),value,label)
        check(int(re.search("Self::"+label+r" => \(\d+, (0x\w+)", src)[1],0),value,label)
    fecs = (ROOT / "src/core/fecs.rs").read_text()
    for suffix in ["", "_V2"]:
        kind = number(headers, "NV_EVENT_BUFFER_RECORD_TYPE_FECS_CTX_SWITCH"+suffix)
        if f"{kind} => Some" not in fecs or f"r.kind != {kind}" not in fecs:
            raise ValueError("FECS record type "+suffix)


def fields(headers, temp):
    def bits(name):
        r = re.search(r"#define\s+" + name + r"\s+(?:MW\()?(\d+):(\d+)", headers)
        if not r:
            raise ValueError("missing field "+name)
        return int(r[2]), int(r[1])-int(r[2])+1

    def mask(name):
        shift, n = bits(name)
        return ((1 << n) - 1) << shift

    rust = ["use rupti::report::*; fn main() {"]
    for i in range(64):
        lo, hi = (1 << i) & 0xffffffff, (1 << i) >> 32
        addr = (lo & mask("NVC56F_GP_ENTRY0_GET")) | ((hi & mask("NVC56F_GP_ENTRY1_GET_HI")) << 32)
        length = (hi & mask("NVC56F_GP_ENTRY1_LENGTH")) >> bits("NVC56F_GP_ENTRY1_LENGTH")[0]
        rust.append(f"assert_eq!(gpfifo({lo},{hi}),({addr},{length}));")
    for i in range(32):
        x = 2 ^ (1 << i)
        release = mask("NVC56F_SEMAPHORED_OPERATION") | mask("NVC56F_SEMAPHORED_RELEASE_SIZE")
        expected = (x & release) == number(headers, "NVC56F_SEMAPHORED_OPERATION_RELEASE")
        rust.append(f"assert_eq!(release16({x}),{str(expected).lower()});")
    for version, prefix in [(3, "NVC6C0_QMDV03_00_"),(3,"NVC9C0_QMDV03_00_"),(5,"NVCEC0_QMDV05_00_")]:
        for slot in range(2):
            v5 = version == 5
            base = prefix + (f"RELEASE_SEMAPHORE{slot}_" if v5 else f"RELEASE{slot}_")
            va = base + ("ADDR_" if v5 else "ADDRESS_")
            major, width = bits(prefix + "QMD_MAJOR_VERSION")
            if v5:
                def offset(field):
                    m = re.search(prefix + field + r"\(i\)\s+MW\(\((\d+)\+\(i\)\*(\d+)\):\((\d+)\+\(i\)\*(\d+)\)\)", headers)
                    return int(m[3])+slot*int(m[4]),int(m[1])-int(m[3])+1
                enable, _ = offset("RELEASE_ENABLE")
                size, sw = offset("RELEASE_STRUCTURE_SIZE")
            else:
                enable, _ = bits(base+"ENABLE")
                size, sw = bits(base+"STRUCTURE_SIZE")
            lo, lw = bits(va+"LOWER")
            hi, hw = bits(va+"UPPER")
            pay, pw = bits(base+"PAYLOAD_LOWER")
            rust.append(f"""{{ let mut w = [0u32;32]; w[{major//32}] = {version} << {major%32};
            w[{enable//32}] |= 1 << {enable%32};
            for i in 0..1024 {{
                let mut x = w; x[i/32] ^= 1 << (i%32);
                let valid = !({major}..{major+width}).contains(&i) && i != {enable} && !({size}..{size+sw}).contains(&i);
                let addr = if ({lo}..{lo+lw}).contains(&i) {{1u64 << (i-{lo})}}
                    else if ({hi}..{hi+hw}).contains(&i) {{1u64 << (i-{hi}+32)}} else {{0}};
                let payload = if ({pay}..{pay+pw}).contains(&i) {{1u32 << (i-{pay})}} else {{0}};
                assert_eq!(qmd(&x,{str(v5).lower()},{slot}),valid.then_some((addr,payload)));
            }} }}""")
    # The raw sample format is published separately from the RM allocation ABI.
    for cls, width in (("PMAHeader",32), ("PMASampleAmpere8B",64), ("PMASampleBlackwell9B",72)):
        spec = headers.split("class "+cls+"(PacketType):")[1].split("@property")[0]
        for i in range(width):
            raw = 1 << i
            values = {key:(raw >> int(lo)) & ((1 << (int(hi)-int(lo)+1))-1)
                      for key,hi,lo in re.findall(r"(\w+)\s*= bits\[(\d+):(\d+)\]",spec)}
            if width == 32:
                tpc = values["tpc_id_lo"] | (values["tpc_id_hi"] << 8)
                rust.append(f"""let h = rupti::pc::header({raw}).unwrap();
                    assert_eq!((h.len,h.tpc,h.dropped as u32),({values['num_bytes']},{tpc},{values['dropped']}));""")
                continue
            if width == 64:
                call = f"ampere({raw})"
                wave = values["wave_id"]
            else:
                call = f"blackwell({raw % (1<<64)},{raw>>64})"
                wave = values["wave_hi"] << 4 | values["wave_lo"]
            rust.append(f"""let s = rupti::pc::{call};
                assert_eq!((s.pc,s.key,s.wave,s.active as u8),
                    ({values['pc_raw'] << 4},{values['stall_key']},{wave},{values['active']}));""")
    for arch in ("AMPERE", "BLACKWELL"):
        mapping = headers.split("STALL_KEY_MAP_"+arch+":")[1].split("}")[0]
        reasons = {int(x,0):int(re.search(r"(?m)^  "+y+r" = (\d+)",headers)[1])
                   for x,y in re.findall(r"(0x\w+|\d+): StallReason\.(\w+)",mapping)}
        table = [reasons.get(i,11) for i in range(256)]
        rust.append(f"""for (i,r) in {table}.into_iter().enumerate() {{
            assert_eq!(rupti::pc::reason(i as u8,{str(arch=="BLACKWELL").lower()}),r);
        }}""")
    for profile,sizes in [(12,[88,88,208,40,40,208,56,40,24]),(13,[96,88,216,40,40,216,56,56,24])]:
        sizes += [56,56,96 if profile == 12 else 112,24,80,128]
        for kind,size in zip([1,2,3,4,5,10,36,38,39,12,17,22,37,45,49], sizes):
            rust.append(f"assert_eq!(rupti::activity::size({kind},{profile}),{size});")
    rust.append("}")
    path = temp / "wire.rs"
    path.write_text("\n".join(rust))
    subprocess.run(["rustc", "--edition=2021", "--extern", f"rupti={temp/'librupti.rlib'}",
                    path, "-o", temp/"wire"], check=True)
    subprocess.run([temp/"wire"], check=True)


if __name__ == "__main__":
    import sys
    os.chdir(ROOT)
    if sys.argv[1:]:
        adapters()
        for path in sys.argv[1:]:
            binary(path)
    else:
        headers = "\n".join(header(key, item) for key, item in LOCK.items())
        commands(headers)
        with tempfile.TemporaryDirectory() as directory:
            layouts_check(headers, Path(directory))
            fields(headers, Path(directory))
            temp = Path(directory)
            subprocess.run(["rustc", "--edition=2021", "--test", "tests/rust/profiler_rm.rs",
                            "--extern", f"rupti={temp/'librupti.rlib'}",
                            "-o", temp/"profiler_rm"], check=True)
            subprocess.run([temp/"profiler_rm"], check=True)
        print("Pinned OpenRM commands, layouts and report bitfields passed")
