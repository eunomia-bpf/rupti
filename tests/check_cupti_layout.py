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
use rupti_core::activity::{copy_detail, encode, external, size, Work};
use std::io::{self,Write};
fn main() {
    let profile = std::env::args().nth(1).unwrap().parse().unwrap();
    let mut out = io::stdout().lock();
    for kind in [1, 2, 3, 10, 36, 38, 12, 17, 22, 37, 45, 49] {
        let w = Work {kind, id:12, device:13, context:14, stream:15,
            detail:if kind == 1 {copy_detail(1)} else {17}, bytes:19, name:20,
            grid:[21,22,23], block:[24,25,26], dynamic:27, graph:28, node:29,
            event:30, runtime:1, sequence:32};
        for word in &encode(&w,100,200,33)[..size(kind,profile)/8] {
            out.write_all(&word.to_le_bytes()).unwrap();
        }
    }
    for word in external(2,34,12) {
        out.write_all(&word.to_le_bytes()).unwrap();
    }
    assert_eq!(size(3,14),224);
    assert_eq!(size(10,14),224);
}
"""


def records(major, includes):
    compiler = os.environ.get("CC", "cc")
    subprocess.run(["c++", "-std=c++17", "-fsyntax-only", *["-I"+d for d in includes],
                    "tests/profiler_layout.cpp"], check=True)
    with tempfile.TemporaryDirectory() as directory:
        out = Path(directory)
        subprocess.run([compiler, "-std=c11", "-DCHECK_RECORDS", f"-DPROFILE={major}",
                        *["-I"+d for d in includes], "tests/cupti_layout.c", "-o", out/"read"], check=True)
        subprocess.run(["rustc", "--edition=2021", "--crate-name=rupti_core", "--crate-type=rlib",
                        "core/src/lib.rs", "-o", out/"librupti_core.rlib"], check=True)
        subprocess.run(["rustc", "--edition=2021", "--extern", f"rupti_core={out/'librupti_core.rlib'}",
                        "-", "-o", out/"encode"], input=encoder.encode(), check=True)
        data = subprocess.check_output([out/"encode", str(major)])
        run = ["qemu-aarch64", "-L", "/usr/aarch64-linux-gnu"] if compiler.startswith("aarch64-") else []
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
