#!/usr/bin/env python3
"""Generate and kernel-check the exact hard prefix of the finite terminal sieve."""

import argparse
import os
from pathlib import Path
import subprocess
from time import monotonic


PROJECT = Path(__file__).resolve().parent.parent
SOURCE = PROJECT / "OppermannP2"
BUILD = PROJECT / ".lake/build/lib/lean"
LEGENDRE = PROJECT.parent / "legendre-p2/lean/.lake/build/lib/lean"
PREFIX = "OppermannP2.FiniteTerminalHard."
NAMESPACE = "OppermannP2.HalfTerminalQuadratic.HardReplay."
FIRST = 448
LAST = 1600
EXACT_LIMIT = 2816


def block_source(start, stop, stride):
    name = f"Through{stop}"
    previous = f"Through{start}"
    if start == FIRST:
        module = "OppermannP2.HalfTerminalQuadraticHardProgram"
        input_word = "packedSeed"
        joined = f"theorem complete : scan {FIRST} {stop-FIRST} packedSeed=some output := checked"
    else:
        module = PREFIX + previous
        prefix = previous + "."
        input_word = prefix + "output"
        joined = f"""theorem complete : scan {FIRST} {stop-FIRST} packedSeed=some output :=
  @scan_join {FIRST} {start-FIRST} {stop-start} packedSeed {input_word} output
    {prefix}complete checked"""
    return f"""import {module}

/-! Kernel replay of the finite terminal hard prefix through score {stop}. -/

namespace {NAMESPACE}{name}

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

terminalHardReplay% {start}, {stop-start}, {stride} from {input_word}

{joined}

#print axioms complete

end {NAMESPACE}{name}
"""


def compile_module(module, env, memory):
    relative = Path(*module.split("."))
    source = (PROJECT / relative).with_suffix(".lean")
    output = (BUILD / relative).with_suffix(".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    pending = output.with_suffix(".pending.olean")
    result = subprocess.run(
        ["nice", "-n", "10", "lean", "-j1", f"-M{memory}", "-o", str(pending), str(source)],
        env=env, cwd=PROJECT, check=False,
    )
    if result.returncode:
        pending.unlink(missing_ok=True)
        raise SystemExit(result.returncode)
    for file in output.parent.glob(pending.name.split(".olean")[0] + ".*"):
        target = file.with_name(file.name.replace(".pending", "", 1))
        file.replace(target)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stop", type=int, default=LAST)
    parser.add_argument("--block-size", type=int, default=64)
    parser.add_argument("--stride", type=int, default=8)
    parser.add_argument("--memory", type=int, default=8500)
    parser.add_argument("--rebuild", action="store_true")
    args = parser.parse_args()
    if not FIRST < args.stop <= EXACT_LIMIT or not 0 < args.stride <= args.block_size:
        parser.error(f"the stop must be in ({FIRST},{EXACT_LIMIT}] and the stride must fit a block")
    env = os.environ.copy()
    lake_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=PROJECT, text=True,
    ).strip()
    env["LEAN_PATH"] = os.pathsep.join((str(LEGENDRE), lake_path))
    env["LEAN_NUM_THREADS"] = "1"
    directory = SOURCE / "FiniteTerminalHard"
    directory.mkdir(exist_ok=True)
    rebuilding = args.rebuild
    for start in range(FIRST, args.stop, args.block_size):
        stop = min(start + args.block_size, args.stop)
        stem = f"Through{stop}"
        path = directory / f"{stem}.lean"
        content = block_source(start, stop, args.stride)
        if not path.exists() or path.read_text() != content:
            path.write_text(content)
            rebuilding = True
        output = BUILD / "OppermannP2/FiniteTerminalHard" / f"{stem}.olean"
        if rebuilding or not output.exists() or output.stat().st_mtime_ns < path.stat().st_mtime_ns:
            start_time = monotonic()
            compile_module(PREFIX + stem, env, args.memory)
            print(f"Hard prefix through {stop} checked in {monotonic()-start_time:.2f}s", flush=True)
            rebuilding = True
        else:
            print(f"Reused checked hard prefix through {stop}", flush=True)


if __name__ == "__main__":
    main()
