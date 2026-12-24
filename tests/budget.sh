#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
exec python3 - <<'PY'
from pathlib import Path
import re

# Keep quoted comment delimiters and count code on either side of block comments.
tokens = re.compile(r'''r(?P<hash>#+)".*?"(?P=hash)|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])'|//[^\n]*|/\*''', re.S)
block = re.compile(r"/\*|\*/")


def sloc(path):
    source = path.read_text()
    if path.name == "apis":
        return sum(bool(line.strip()) and not line.lstrip().startswith("#")
                   for line in source.splitlines())
    parts = []
    start = 0
    pos = 0
    while match := tokens.search(source, pos):
        pos = match.end()
        if not match[0].startswith("/"):
            continue
        parts.append(source[start:match.start()])
        if match[0] == "/*":
            depth = 1
            while depth:
                delimiter = block.search(source, pos)
                if not delimiter:
                    raise ValueError(f"{path}: unterminated block comment")
                pos = delimiter.end()
                if delimiter[0] == "*/":
                    depth -= 1
                elif path.suffix == ".rs":
                    depth += 1
            parts.append("\n" * source.count("\n", match.start(), pos))
        start = pos
    parts.append(source[start:])
    return sum(bool(line.strip()) for line in "".join(parts).splitlines())


def tree(root):
    return sum(sloc(p) for p in Path(root).rglob("*") if p.is_file())


# Unified root src/ layout (no core/ vs ffi/ split).
boundary_files = ("src/common.rs", "src/counters.rs", "src/graph_ffi.rs", "src/profiler.rs", "src/rm.rs")
atomic = sloc(Path("src/atomic.rs"))
ffi = sum(sloc(Path(f)) for f in boundary_files) + sloc(Path("build.rs"))
core = tree("src") - atomic - sum(sloc(Path(f)) for f in boundary_files)
cupti = tree("cupti/src") + sloc(Path("cupti/build.rs"))
headers = tree("include")
boundary = ffi + cupti + headers
tcb = boundary + atomic
total = core + tcb
print(f"Production SLOC: {total} (non-blank, non-comment)")
print(f"Verified core modules: {core} ({core / total:.2%})")
print(f"Unverified FFI/C: {boundary} (FFI {ffi}, CUPTI {cupti}, headers {headers})")
print(f"Verified core : FFI/C = {core}:{boundary} ({core / boundary:.3f})")
print(f"Native TCB: {tcb} ({tcb / total:.2%}, including {atomic} atomic adapter SLOC)")

# Unsafe surface and cyclomatic-complexity guardrails for Rust FFI/CUPTI crates.
unsafe_boundary = {"src/common.rs", "src/counters.rs", "src/graph_ffi.rs", "src/lib.rs", "src/profiler.rs", "src/rm.rs"}
for rs in sorted(Path("src").glob("*.rs")):
    if str(rs) not in unsafe_boundary:
        assert "#![forbid(unsafe_code)]" in rs.read_text(), f"{rs} must forbid unsafe_code" 
for crate_lib in ("src/lib.rs", "cupti/src/lib.rs"):
    assert "#![deny(unsafe_op_in_unsafe_fn)]" in Path(crate_lib).read_text(), f"{crate_lib} must deny unsafe_op_in_unsafe_fn"

def rust_fn_cc(path: Path):
    txt = re.sub(r"//[^\n]*", "", path.read_text())
    txt = re.sub(r'"(?:\\.|[^"\\])*"', '""', txt)
    out = []
    for m in re.finditer(r'(?:pub(?:\([^)]*\))?\s+)?(?:unsafe\s+)?(?:extern\s+"[^"]*"\s+)?fn\s+([A-Za-z_]\w*)\s*(?:<[^>]*>)?\s*\(', txt):
        pos = m.end()
        depth = 1
        while pos < len(txt) and depth > 0:
            if txt[pos] == "(": depth += 1
            elif txt[pos] == ")": depth -= 1
            pos += 1
        brace = txt.find("{", pos)
        semi = txt.find(";", pos)
        if brace < 0 or (0 <= semi < brace):
            continue
        bdepth, end = 1, brace + 1
        while end < len(txt) and bdepth > 0:
            if txt[end] == "{": bdepth += 1
            elif txt[end] == "}": bdepth -= 1
            end += 1
        body = txt[brace:end]
        cc = 1 + len(re.findall(r"\b(if|else\s+if|for|while|loop|match)\b", body)) + len(re.findall(r"&&|\|\||\?", body))
        out.append((cc, f"{path}:{m.group(1)}"))
    return out

max_cc = (0, "")
unsafe_blocks = 0
transmutes = 0
cc_targets = {Path(f) for f in boundary_files} | set(Path("cupti/src").glob("*.rs"))
for d in ("src", "cupti/src"):
    for rs in sorted(Path(d).glob("*.rs")):
        raw = rs.read_text()
        unsafe_blocks += len(re.findall(r"\bunsafe\s*\{", raw))
        transmutes += len(re.findall(r"\btransmute\b", raw))
        if rs in cc_targets:
            for item in rust_fn_cc(rs):
                if item > max_cc:
                    max_cc = item
assert transmutes == 0, f"unexpected transmute count in Rust FFI/CUPTI: {transmutes}"
assert max_cc[0] <= 20, f"Rust FFI/CUPTI function {max_cc[1]} exceeds CC<=20 (got {max_cc[0]})"
print(f"Rust FFI/CUPTI unsafe blocks: {unsafe_blocks} (transmute={transmutes}, max CC={max_cc[0]} in {max_cc[1]})")
PY
