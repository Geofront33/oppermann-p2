#!/usr/bin/env python3
"""Generate and replay bounded Lean stages for the compact Chebyshev estimate."""

import argparse
from dataclasses import dataclass
import fcntl
import os
from pathlib import Path
import subprocess
import sys
import time

START = 10_032_787
TARGET = 1 << 28
MAX_TILE_BITS = 1 << 19
MAX_TILE_BLOCKS = 32
TILES_PER_STAGE = 4
BASE = "OppermannP2.Analytic."
CERT = BASE + "CompactThetaCertificate."


@dataclass(frozen=True)
class Tile:
    origin: int
    width: int
    blocks: tuple[int, ...]


def plan_tiles():
    point = START
    while point < TARGET:
        origin = point
        blocks = []
        while point < TARGET and len(blocks) < MAX_TILE_BLOCKS:
            depth = point.bit_length() - 1 - 11 - 3
            width = 8 << depth
            if point + width - origin > MAX_TILE_BITS:
                break
            blocks.append(depth)
            point += width
        if not blocks:
            raise RuntimeError(f"No compatible sieve tile at {origin}")
        yield Tile(origin, point - origin, tuple(blocks))


def stage_source(index, tiles, previous_state, previous_proof, previous_module):
    lines = [
        f"import {previous_module}",
        "",
        "namespace OppermannP2.CompactThetaCount",
        "",
        "set_option Elab.async false",
        "set_option compiler.relaxedMetaCheck true",
        "set_option maxRecDepth 30000",
        "set_option maxHeartbeats 0",
        "set_option exponentiation.threshold 1000000",
        "",
    ]
    for offset, tile in enumerate(tiles):
        state = f"compact{index:04d}_{offset}"
        proof = f"{state}_valid"
        width_exponents = ", ".join(str(k) for k in tile.blocks)
        lines.append(
            f"checkedCompactThetaChunk {state} after {previous_state} from {previous_proof}"
            f" at {tile.origin} width {tile.width} using [{width_exponents}]"
        )
        previous_state, previous_proof = state, proof
    lines.extend(["", "end OppermannP2.CompactThetaCount", ""])
    return "\n".join(lines), previous_state, previous_proof


def complete_source(last_module, last_state, last_proof):
    return f"""import {last_module}

namespace OppermannP2.CompactThetaCount

open Real Chebyshev

/-- The checked quartic error bound across the compact middle range. -/
theorem quartic_compact {{x : ℝ}} (lo : 10000019 ≤ x) (hi : x ≤ (2:ℝ)^28) :
    |theta x-x| ≤ 151.3*x/(log x)^4 := by
  have terminal : (2:ℝ)^28 < ({last_state}.point : ℝ) := by norm_num [{last_state}]
  exact quartic_of_relative ((by norm_num : (1:ℝ) < 10000019).trans_le lo) hi
    ({last_proof}.2 x lo (hi.trans_lt terminal))

#print axioms quartic_compact

end OppermannP2.CompactThetaCount
"""


def path_for(root, module, suffix):
    return (root / Path(*module.split("."))).with_suffix(suffix)


def generate(source, content):
    if source.exists():
        if source.read_text() != content:
            raise RuntimeError(f"Generated Lean source differs from existing {source}")
        return
    source.parent.mkdir(parents=True, exist_ok=True)
    scratch = source.with_suffix(".lean.tmp")
    scratch.write_text(content)
    scratch.replace(source)


def compile_module(module, prerequisites, memory, lean_path=None):
    source = path_for(Path("."), module, ".lean")
    olean = path_for(Path(".lake/build/lib/lean"), module, ".olean")
    if olean.exists() and olean.stat().st_mtime_ns >= max(
        [source.stat().st_mtime_ns] + [p.stat().st_mtime_ns for p in prerequisites]
    ):
        return olean, "retained"
    olean.parent.mkdir(parents=True, exist_ok=True)
    temporary = olean.with_suffix(".staged.olean")
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    command = ["lake", "env", "lean"]
    if lean_path is not None:
        env["LEAN_PATH"] = lean_path
        command = ["lean"]
    subprocess.run(
        [*command, "-j1", f"-M{memory}", "-o", str(temporary), str(source)],
        check=True,
        env=env,
    )
    temporary.replace(olean)
    return olean, "checked"


def replay(args):
    tiles = list(plan_tiles())
    stages = [
        tiles[start : start + TILES_PER_STAGE]
        for start in range(0, len(tiles), TILES_PER_STAGE)
    ]
    endpoint = tiles[-1].origin + tiles[-1].width
    print(
        f"{sum(len(tile.blocks) for tile in tiles)} blocks in {len(tiles)} tiles and "
        f"{len(stages)} Lean stages, endpoint {endpoint}",
        flush=True,
    )
    if args.plan:
        return
    generic, _ = compile_module(BASE + "CompactThetaCount", [], args.memory)
    fast, _ = compile_module(BASE + "CompactThetaFastCount", [], args.memory)
    pilot, _ = compile_module(BASE + "CompactThetaPilot", [generic, fast], args.memory)
    previous, _ = compile_module(BASE + "CompactThetaBatch", [pilot], args.memory)
    previous_module = BASE + "CompactThetaBatch"
    previous_state, previous_proof = "pilotBatchEnd", "pilotThrough"

    for index, stage in enumerate(stages, start=1):
        if args.stages is not None and index > args.stages:
            return
        module = CERT + f"Stage{index:04d}"
        source = path_for(Path("."), module, ".lean")
        content, previous_state, previous_proof = stage_source(
            index, stage, previous_state, previous_proof, previous_module
        )
        generate(source, content)
        start = time.monotonic()
        previous, status = compile_module(module, [previous], args.memory)
        previous_module = module
        last = stage[-1].origin + stage[-1].width
        print(f"{status} {module} through {last} in {time.monotonic()-start:.2f}s", flush=True)

    module = CERT + "Complete"
    generate(
        path_for(Path("."), module, ".lean"),
        complete_source(previous_module, previous_state, previous_proof),
    )
    compile_module(module, [previous], args.memory)
    print(f"Checked quartic_compact through {TARGET}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", action="store_true", help="print the plan and exit")
    parser.add_argument("--stages", type=int, help="stop after this many certificate stages")
    parser.add_argument("--memory", type=int, default=7168, help="Lean memory limit in MiB")
    args = parser.parse_args()

    os.chdir(Path(__file__).resolve().parent.parent)
    if args.plan:
        replay(args)
        return
    Path(".lake").mkdir(exist_ok=True)
    with Path(".lake/compact-theta.lock").open("w") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            sys.exit("A compact theta certificate replay is already running")
        replay(args)


if __name__ == "__main__":
    main()
