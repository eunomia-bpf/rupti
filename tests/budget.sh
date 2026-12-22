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


# The native atomic adapter is safe Rust, but cfg(charon) excludes it from extraction.
atomic = sloc(Path("core/src/atomic.rs"))
core = tree("core/src") - atomic
ffi = tree("ffi/src") + sloc(Path("ffi/build.rs"))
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
PY
