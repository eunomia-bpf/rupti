"""Recheck the same proof against an original and a mutated MIR body on stdin."""
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent
# Standalone invocations need the same project and dependency paths as lake env.
env = os.environ.copy()
env["LEAN_PATH"] = subprocess.check_output(
    ["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True
).strip()

runtime = (ROOT / "Rupti/Runtime.lean").read_text()
proofs = (ROOT / "Rupti/Proofs/RuntimeOrder/ActivityConfig.lean").read_text()
cases = (
    ("periodic_join", "join_edges", "_25 = move _26 == const 0i32", "_25 = move _26 != const 0i32"),
    ("periodic_configure", "controller_edges", "move _6, const true, move _8", "move _6, const false, move _8"),
    ("buffers_selected", "selected_coordinates", "_4 = copy filter._1", "_4 = const 0u32"),
)


def check(function, claim, original, replacement):
    name = "cupti_" + function
    start = runtime.index(f"def «{name}»")
    body = runtime[start:runtime.index("\n\n", start)].replace(name, "sample")
    start = proofs.index(f"theorem activity_{claim} :")
    theorem = proofs[start:proofs.index("\n\n", start)].replace(name, "sample")
    if body.count(original) != 1:
        raise ValueError(f"expected one mutation site in {function}")
    for mutate in (False, True):
        definition = body.replace(original, replacement) if mutate else body
        source = f"""import Rupti.Proofs.RuntimeOrder.OperandBytes
namespace Flow.RuntimeOrder
open Flow Flow.Runtime
{definition}
{theorem}
end Flow.RuntimeOrder
"""
        run = subprocess.run(["lean", "--stdin", "--json"], cwd=ROOT, env=env, input=source,
                             capture_output=True, text=True)
        errors = [m for m in map(json.loads, run.stdout.splitlines()) if m["severity"] == "error"]
        if not mutate and run.returncode == 0:
            continue
        if (mutate and run.returncode == 1 and len(errors) == 1
                and errors[0]["pos"]["line"] == source.splitlines().index("  decide +kernel") + 1
                and "(kernel) application type mismatch" in errors[0]["data"]):
            print(f"{function}: original accepted, mutation rejected", flush=True)
            continue
        raise RuntimeError(f"{function} (mutated={mutate}) unexpected result: {run.stdout} {run.stderr}")


for case in cases:
    check(*case)
