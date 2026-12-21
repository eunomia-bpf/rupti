"""Compile offset assertions against both pinned toolkits without a device."""
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import urllib.request
import zipfile

wheels = {
    12: [
        ("nvidia-cuda-nvcc-cu12", "12.6.85", "d75d9d74599f4d7c0865df19ed21b739e6cb77a6497a3f73d6f61e8038a765e4"),
        ("nvidia-cuda-runtime-cu12", "12.6.77", "ba3b56a4f896141e25e19ab287cd71e52a6a0f4b29d0d31609f60e3b4d5219b7"),
        ("nvidia-cuda-cupti-cu12", "12.6.80", "6768bad6cab4f19e8292125e5f1ac8aa7d1718704012a0e3272a6f61c4bce132"),
    ],
    13: [
        ("nvidia-cuda-crt", "13.0.88", "2c8043c7c9e02492716426e9919fc78d2c5b3b2a7a768a88e952676b08aa55a4"),
        ("nvidia-cuda-runtime", "13.0.88", "422a38f7c739ecbdd3a4b6ec7ed0a1d74db43d8e9bc26685f3d845638922b178"),
        ("nvidia-cuda-cupti", "13.0.85", "4eb01c08e859bf924d222250d2e8f8b8ff6d3db4721288cf35d14252a4d933c8"),
    ],
}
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
                    archive.extract(member, cache.parent / str(major))
                    directory = str(cache.parent / str(major) / member.split("/include/")[0] / "include")
                    if directory not in includes:
                        includes.append(directory)
    subprocess.run([os.environ.get("CC","cc"),"-std=c11","-fsyntax-only",f"-DPROFILE={major}",
                    *["-I"+d for d in includes],"tests/cupti_layout.c"],check=True)
    print(f"CUPTI {major} layout passed")
