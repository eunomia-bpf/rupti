"""Generate a C layout reader for the flat public typedefs, including callbacks."""
import pathlib
import re

header = pathlib.Path("include/rupti.h").read_text()
header = re.sub(r"/\*.*?\*/", "", header, flags=re.S)
structs = re.findall(r"typedef\s+struct\s*\{([^{}]+)\}\s*(rupti_\w+)\s*;", header)
if not structs or len(structs) != len(re.findall(r"\btypedef\s+struct\b", header)):
    raise ValueError("unrecognized struct declaration")
print('#include "rupti.h"\n#include <stdio.h>\nint main(void) {')
for body, name in sorted(structs, key=lambda pair: pair[1]):
    print(f'printf("{name} %zu/%zu", sizeof({name}), _Alignof({name}));')
    for declaration in body.strip().rstrip(";").split(";"):
        callback = re.fullmatch(r"\s*\w+\s*\(\*(\w+)\)\(.*\)", declaration, re.S)
        if callback:
            fields = [callback[1]]
        else:
            fields = []
            for field in declaration.strip().split(None, 1)[1].split(","):
                match = re.fullmatch(r"\s*\*?(\w+)(?:\[\d+\])?\s*", field)
                if not match:
                    raise ValueError(declaration)
                fields.append(match[1])
        for field in fields:
            print(f'printf(" {field}=%zu/%zu", offsetof({name}, {field}), sizeof((({name} *)0)->{field}));')
    print("puts(\"\");")
print("return 0;\n}")
