"""Compile offset assertions against both pinned toolkits without a device."""
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile
import urllib.request
import zipfile

wheels = {
    12: [
        ("nvidia-cuda-nvcc-cu12", "12.9.86", "5d6a0d32fdc7ea39917c20065614ae93add6f577d840233237ff08e9a38f58f0"),
        ("nvidia-cuda-runtime-cu12", "12.9.79", "25bba2dfb01d48a9b59ca474a1ac43c6ebf7011f1b0b8cc44f54eb6ac48a96c3"),
        ("nvidia-cuda-cupti-cu12", "12.9.79", "096bcf334f13e1984ba36685ad4c1d6347db214de03dbb6eebb237b41d9d934f"),
    ],
    13: [
        ("nvidia-cuda-crt", "13.5.79", "3f0bb34086652b99925eba59087b095fd10d5f9569c25bcb73e666ba4ebebb94"),
        ("nvidia-cuda-runtime", "13.5.76", "9b23c3a1cfd00e47ab730c5f74c5ae75521feb803bf4e65b7870e8b6bbff5f13"),
        ("nvidia-cuda-cupti", "13.5.76", "443617781b1f25474f1d7f0c48898cddc13a357f7b64f4ee7e003f2d2d8c97ec"),
    ],
}

encoder = """
use rupti::activity::{apply_kernel_extra, apply_mem_extra, copy_detail, copy_detail_mem, encode, external, runtime_memcpy_dir, size, sm_shared_memory_executed, KernelExtra, KernelResources, Work};
use rupti::activity::{chip_id_from_rm, chip_id_from_cc, next_handle, lookup_handle};
use std::io::{self,Write};
fn main() {
    let profile = std::env::args().nth(1).unwrap().parse().unwrap();
    let mut out = io::stdout().lock();
    for kind in [1, 2, 3, 10, 36, 38, 12, 17, 22, 37, 45, 49] {
        let mut w = Work {kind, id:12, device:13, context:14, stream:15,
            detail:if kind == 1 {copy_detail(1)} else {17}, bytes:19, name:20,
            grid:[21,22,23], block:[24,25,26], dynamic:27, graph:28, node:29,
            event:if kind == 2 {0} else {30}, runtime:1, sequence:if kind == 49 {1} else {32}};
        if kind == 3 || kind == 10 {
            w.set_kernel(&KernelResources {registers_per_thread:301,shared_memory_config:75,
                static_shared_memory:17,local_memory_per_thread:64,shared_memory_executed:98304,
                cluster:[4,2,1],cache_config:0x21,padding:0});
        }
        for word in &encode(&w,100,200,33)[..size(kind,profile)/8] {
            out.write_all(&word.to_le_bytes()).unwrap();
        }
    }
    for word in external(2,34,12) {
        out.write_all(&word.to_le_bytes()).unwrap();
    }
    if profile == 14 {
        let mut wk = Work {kind:10, id:12, device:13, context:14, stream:15,
            detail:0, bytes:0, name:20, grid:[4,1,1], block:[128,1,1], dynamic:232448,
            graph:28, node:29, event:0, runtime:1, sequence:0};
        let exec = sm_shared_memory_executed(9, 0, 232448, 0, 232448, 100);
        wk.set_kernel(&KernelResources {registers_per_thread:64, shared_memory_config:2,
            static_shared_memory:0, local_memory_per_thread:0, shared_memory_executed:exec,
            cluster:[4,1,1], cache_config:0, padding:0});
        let ext = KernelExtra {channel_id:7, channel_type:1, max_potential_cluster_size:8,
            max_active_clusters:4, local_memory_total:270_336_000, priority:-3,
            is_carveout_requested:1, carveout_requested:100, shmem_limit_config:1, pad:0};
        let words = apply_kernel_extra(encode(&wk, 100, 200, 0), &ext);
        for word in &words[..size(10, 14)/8] {
            out.write_all(&word.to_le_bytes()).unwrap();
        }
        let dir = runtime_memcpy_dir(3, 0, 0);
        let wm = Work {kind:1, id:12, device:13, context:14, stream:15,
            detail:copy_detail_mem(dir, 0, 0), bytes:4096, name:0, grid:[0;3], block:[0;3],
            dynamic:0, graph:77, node:99, event:1, runtime:1, sequence:0};
        let mwords = apply_mem_extra(encode(&wm, 100, 200, 0), 99, 77, 5, 1);
        for word in &mwords[..size(1, 14)/8] {
            out.write_all(&word.to_le_bytes()).unwrap();
        }
    }
    for (i,code) in [0x130,0x132,0x134,0x136,0x137,0x138,0x140,0x14b,
        0x162,0x164,0x166,0x168,0x167,0x170,0x172,0x173,0x174,0x176,0x177,
        0x17b,0x180,0x192,0x193,0x194,0x196,0x197,0x1a0,0x1a2,0x1a3,0x1a4,
        0x1b2,0x1b3,0x1b5,0x1b6,0x1b7,0x1bb,0x1bc,0x1ac].into_iter().enumerate() {
        assert_eq!(chip_id_from_rm(code & !15,code & 15),i as u32+1);
    }
    assert_eq!(chip_id_from_rm(0x170,0x12),0);
    assert_eq!(chip_id_from_cc(99,0),0);
    assert_eq!(next_handle(u32::MAX-1),0);
    assert_eq!(lookup_handle(1,1,0),0);
    assert_eq!(size(3,14),224);
    assert_eq!(size(10,14),224);
}
"""



stream_dumper = (
    "use rupti::activity::etbl_stream_arg_slot;\n"
    "fn main() {\n"
    "    for d in [6u32, 7u32] {\n"
    "        for id in 0..1024u32 {\n"
    "            let slot = etbl_stream_arg_slot(d, id);\n"
    "            if slot >= 0 {\n"
    '                println!("{d} {id} {slot}");\n'
    "            }\n"
    "        }\n"
    "    }\n"
    "}\n"
)

def check_stream_offsets(major, includes, out, rlib, compiler):
    import re
    subprocess.run(["rustc", "--edition=2021", "--extern", f"rupti={rlib}",
                    "-", "-o", out/"dump_streams"], input=stream_dumper.encode(), check=True)
    rows = []
    for line in subprocess.check_output([out/"dump_streams"], text=True).splitlines():
        d, cid, slot = map(int, line.split())
        rows.append((d, cid, slot))
    assert len(rows) >= 60, f"expected >= 60 stream CBIDs, got {len(rows)}"

    def find_hdr(name):
        for inc in includes:
            p = Path(inc) / name
            if p.exists():
                return p.read_text()
        raise FileNotFoundError(name)

    def parse_enums(txt, prefix):
        return {int(m.group(2)): m.group(1)[len(prefix):]
                for m in re.finditer(rf'({prefix}\w+)\s*=\s*(\d+)', txt)}

    dr_names = parse_enums(find_hdr("cupti_driver_cbid.h"), "CUPTI_DRIVER_TRACE_CBID_")
    rt_names = parse_enums(find_hdr("cupti_runtime_cbid.h"), "CUPTI_RUNTIME_TRACE_CBID_")
    dr_meta = find_hdr("generated_cuda_meta.h")
    rt_meta = find_hdr("generated_cuda_runtime_api_meta.h")

    checks = ["#include <stddef.h>", "#include <cupti.h>"]
    verified = 0
    for d, cid, slot in rows:
        name = (dr_names if d == 6 else rt_names).get(cid)
        if not name:
            continue
        meta = dr_meta if d == 6 else rt_meta
        m = re.search(rf'typedef\s+struct\s+\w+\s*\{{([^}}]*)\}}\s*({re.escape(name)}_params)\s*;', meta, re.S)
        if not m:
            continue
        sm = re.search(r'\b(?:CUstream|cudaStream_t)\s+(\w+)\s*;', m.group(1))
        assert sm, f"No stream field in {m.group(2)} for domain={d} cbid={cid}"
        sname, field = m.group(2), sm.group(1)
        checks.append(
            f'_Static_assert(offsetof({sname}, {field}) == {slot * 8} && '
            f'{slot * 8 + 8} <= sizeof({sname}), "stream offset mismatch for {sname}");'
        )
        verified += 1
    assert verified >= 60, f"too few verified stream structs ({verified}) for CUDA {major}"
    csrc = out / f"stream_offsets_{major}.c"
    csrc.write_text("\n".join(checks) + "\n")
    subprocess.run([compiler, "-std=c11", "-fsyntax-only", *["-I"+d for d in includes], str(csrc)], check=True)


def check_sync_mem_layouts(major, includes, out, compiler):
    checks = (
        "#include <stddef.h>\n"
        "#include <stdint.h>\n"
        "#include <cupti.h>\n"
        "_Static_assert(offsetof(cuMemAlloc_params, dptr) == 0 && sizeof(CUdeviceptr_v1) == 4 &&\n"
        "               offsetof(cuMemAlloc_params, bytesize) == 8 && sizeof(((cuMemAlloc_params *)0)->bytesize) == 4,\n"
        '               "cuMemAlloc_params layout");\n'
        "_Static_assert(offsetof(cuMemAllocPitch_params, dptr) == 0 &&\n"
        "               offsetof(cuMemAllocPitch_params, pPitch) == 8 &&\n"
        "               offsetof(cuMemAllocPitch_params, WidthInBytes) == 16 &&\n"
        "               offsetof(cuMemAllocPitch_params, Height) == 20 &&\n"
        "               sizeof(((cuMemAllocPitch_params *)0)->WidthInBytes) == 4 &&\n"
        "               sizeof(((cuMemAllocPitch_params *)0)->Height) == 4,\n"
        '               "cuMemAllocPitch_params layout");\n'
        "_Static_assert(offsetof(cuMemFree_params, dptr) == 0 && sizeof(cuMemFree_params) == 4,\n"
        '               "cuMemFree_params layout");\n'
        "_Static_assert(offsetof(cuMemAllocPitch_v2_params, dptr) == 0 &&\n"
        "               offsetof(cuMemAllocPitch_v2_params, pPitch) == 8 &&\n"
        "               offsetof(cuMemAllocPitch_v2_params, WidthInBytes) == 16 &&\n"
        "               offsetof(cuMemAllocPitch_v2_params, Height) == 24,\n"
        '               "cuMemAllocPitch_v2_params layout");\n'
        "_Static_assert(offsetof(cudaMallocPitch_v3020_params, devPtr) == 0 &&\n"
        "               offsetof(cudaMallocPitch_v3020_params, pitch) == 8 &&\n"
        "               offsetof(cudaMallocPitch_v3020_params, width) == 16 &&\n"
        "               offsetof(cudaMallocPitch_v3020_params, height) == 24,\n"
        '               "cudaMallocPitch_v3020_params layout");\n'
        "_Static_assert(offsetof(cudaMallocArray_v3020_params, array) == 0 &&\n"
        "               offsetof(cudaMallocArray_v3020_params, desc) == 8 &&\n"
        "               offsetof(cudaMallocArray_v3020_params, width) == 16 &&\n"
        "               offsetof(cudaMallocArray_v3020_params, height) == 24,\n"
        '               "cudaMallocArray_v3020_params layout");\n'
        "_Static_assert(offsetof(cudaFreeArray_v3020_params, array) == 0,\n"
        '               "cudaFreeArray_v3020_params layout");\n'
        "_Static_assert(offsetof(cudaMalloc3D_v3020_params, pitchedDevPtr) == 0 &&\n"
        "               offsetof(cudaMalloc3D_v3020_params, extent) == 8 &&\n"
        "               offsetof(struct cudaPitchedPtr, ptr) == 0 &&\n"
        "               offsetof(struct cudaPitchedPtr, pitch) == 8 &&\n"
        "               offsetof(struct cudaExtent, width) == 0 &&\n"
        "               offsetof(struct cudaExtent, height) == 8 &&\n"
        "               offsetof(struct cudaExtent, depth) == 16 &&\n"
        "               offsetof(struct cudaChannelFormatDesc, x) == 0 &&\n"
        "               offsetof(struct cudaChannelFormatDesc, y) == 4 &&\n"
        "               offsetof(struct cudaChannelFormatDesc, z) == 8 &&\n"
        "               offsetof(struct cudaChannelFormatDesc, w) == 12,\n"
        '               "cudaMalloc3D_v3020_params / channel layout");\n'
    )
    csrc = out / f"sync_mem_layouts_{major}.c"
    csrc.write_text(checks)
    subprocess.run([compiler, "-std=c11", "-fsyntax-only", *["-I"+d for d in includes], str(csrc)], check=True)

def records(major, includes):
    compiler = os.environ.get("CC", "cc")
    subprocess.run(["c++", "-std=c++17", "-fsyntax-only", *["-I"+d for d in includes],
                    "tests/abi/profiler_layout.cpp"], check=True)
    with tempfile.TemporaryDirectory() as directory:
        out = Path(directory)
        subprocess.run([compiler, "-std=c11", "-DCHECK_RECORDS", f"-DPROFILE={major}",
                        *["-I"+d for d in includes], "tests/abi/cupti_layout.c", "-o", out/"read"], check=True)
        subprocess.run(["rustc", "--edition=2021", "--crate-name=rupti", "--crate-type=rlib",
                        "src/lib.rs", "-o", out/"librupti.rlib"], check=True)
        check_stream_offsets(major, includes, out, out/"librupti.rlib", compiler)
        check_sync_mem_layouts(major, includes, out, compiler)
        subprocess.run(["rustc", "--edition=2021", "--extern", f"rupti={out/'librupti.rlib'}",
                        "-", "-o", out/"encode"], input=encoder.encode(), check=True)
        data = subprocess.check_output([out/"encode", str(major)])
        run = ["qemu-aarch64", "-L", "/usr/aarch64-linux-gnu"] if compiler.startswith("aarch64-") else []
        subprocess.run([*run, out/"read"], input=data, check=True)
        if major == 13:
            subprocess.run([compiler, "-std=c11", "-DCHECK_RECORDS", "-DPROFILE=13", "-DKERNEL11",
                            *["-I"+d for d in includes], "tests/abi/cupti_layout.c", "-o", out/"read"], check=True)
            data = subprocess.check_output([out/"encode", "14"])
            subprocess.run([*run, out/"read"], input=data, check=True)

for major, packages in wheels.items():
    includes = []
    for name, version, digest in packages:
        cache = Path("target") / "vendor-headers" / digest
        cache.parent.mkdir(parents=True, exist_ok=True)
        if not cache.exists():
            with urllib.request.urlopen(f"https://pypi.org/pypi/{name}/{version}/json") as src:
                url = next(a["url"] for a in json.load(src)["urls"] if a["digests"]["sha256"] == digest)
            with urllib.request.urlopen(url) as src:
                cache.write_bytes(src.read())
        data = cache.read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"bad wheel digest for {name}")
        with zipfile.ZipFile(io.BytesIO(data)) as archive:
            for member in archive.namelist():
                if "/include/" in member and member.endswith(".h"):
                    archive.extract(member, cache.parent / (str(major) + "-" + digest[:12]))
                    directory = str(cache.parent / (str(major) + "-" + digest[:12]) / member.split("/include/")[0] / "include")
                    if directory not in includes:
                        includes.append(directory)
    records(major, includes)
    print(f"CUPTI {major} layout and encoded records passed")
