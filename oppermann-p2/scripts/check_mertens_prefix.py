#!/usr/bin/env python3
"""Replay the packed Mertens prefix, one Lean module at a time."""

import argparse
import os
from pathlib import Path

from check_joint_refined_family import BUILD, ROOT, SOURCE, audited, compile_module, put


def tranche(lo, hi):
    imports = ["import OppermannP2.Analytic.MobiusMertensBase"]
    if lo > 1:
        imports.append(f"import OppermannP2.Analytic.MobiusMertensThrough{lo}")
    source = "\n".join(imports) + f'''

namespace OppermannP2.MobiusChebyshev.Base18

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

private theorem part : checkPrefix prime values factor {lo+1} {hi-lo} = true :=
  mertensPrefix% prime, values, factor, {lo+1}, {hi-lo}

attribute [local irreducible] checkPrefix

theorem checked_through{hi} : checkPrefix prime values factor 2 {hi-1} = true :=
'''
    if lo == 1:
        source += "  part\n"
    else:
        source += f"  @checkPrefix_join prime values factor 2 {lo-1} {hi-lo} checked_through{lo} part\n"
    return source + f'''
theorem mertens_through{hi} {{n : ℕ}} (fit : n ≤ {hi}) : values n = mertens n :=
  mertens_readout (top:={hi}) (fun p within => prime_valid p (within.trans (by decide : {hi} ≤ 262144)))
    values_zero values_one checked_through{hi} n fit

#print axioms mertens_through{hi}

end OppermannP2.MobiusChebyshev.Base18
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scratch", type=Path)
    parser.add_argument("--through", type=int, required=True)
    parser.add_argument("--resume-at", type=int, default=1)
    parser.add_argument("--width", type=int, default=8192)
    args = parser.parse_args()
    if not 1 <= args.resume_at < args.through <= 262144 or args.width < 1:
        parser.error("expected 1 ≤ start < end ≤ 262144 and a positive width")
    args.scratch.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    sibling = ROOT.parent / "legendre-p2" / "lean" / ".lake" / "build" / "lib" / "lean"
    env["LEAN_PATH"] = os.pathsep.join([str(sibling), env.get("LEAN_PATH", "")]).rstrip(os.pathsep)
    env["LEAN_NUM_THREADS"] = "1"
    modules = ["MobiusChebyshev", "MobiusMertensReplay", "MobiusMertensPilot", "MobiusMertensBase"]
    for module in modules:
        name = f"Analytic/{module}"
        src = SOURCE / f"{name}.lean"
        obj = BUILD / f"{name}.olean"
        if not obj.exists() or obj.stat().st_mtime_ns < src.stat().st_mtime_ns:
            compile_module(name, args.scratch / f"{module}.log", env)
    lo = args.resume_at
    while lo < args.through:
        hi = min(lo + args.width, args.through)
        module = f"MobiusMertensThrough{hi}"
        name = f"Analytic/{module}"
        put(SOURCE / f"{name}.lean", tranche(lo, hi).encode())
        log = args.scratch / f"{module}.log"
        compile_module(name, log, env)
        audited(log)
        print(f"checked Mertens words through {hi}", flush=True)
        lo = hi


if __name__ == "__main__":
    main()
