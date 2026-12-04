#!/usr/bin/env python3
"""Replay finite ψ bounds from the checked 4,195,357 carry."""

import argparse
import fcntl
import os
from pathlib import Path
import sys
import time

sys.dont_write_bytecode = True
from verify_compact_theta import BASE, compile_module, generate, path_for

START = 4_195_357
TOP = 1 << 28
# Every block length is a multiple of eight, so the last carry can reach TOP + 5.
FINAL_SITE = TOP + START % 8


def stage_source(previous_module, point, previous_state, previous_proof, stage, args):
    lines = [
        f"import {previous_module}",
        "",
        "namespace OppermannP2.ButheTransfer",
        "",
        "set_option Elab.async false",
        "set_option compiler.relaxedMetaCheck true",
        "set_option maxRecDepth 40000",
        "set_option maxHeartbeats 0",
        "set_option exponentiation.threshold 1000000",
        "",
    ]
    for tile in range(args.tiles_per_stage):
        if point >= FINAL_SITE:
            break
        width = min(args.tile_width, FINAL_SITE - point)
        if point == START:
            width = min(width, 32768)
        current = f"sparsePsi{stage:04d}_{tile}"
        lines.append(
            f"checkedSparsePsiTile {current} after {previous_state} from {previous_proof}"
            f" at {point} width {width} depth {args.max_depth}"
        )
        previous_state, previous_proof = current, f"{current}_valid"
        point += width
    lines.extend(["", "end OppermannP2.ButheTransfer", ""])
    return "\n".join(lines), point, previous_state, previous_proof


def complete_source(module, state, proof, target):
    return f"""import {module}

namespace OppermannP2.ButheTransfer

/-- Direct finite ψ estimate from the sparse-block checked prefix. -/
theorem psiBand_sparse_{target} : PsiBand {target} 0.81 := by
  intro x hx hi
  exact {proof}.2 x hx (hi.trans_lt (by norm_num [{state}]))

#print axioms psiBand_sparse_{target}

end OppermannP2.ButheTransfer
"""


def run(args):
    prefix = (
        BASE + "SparsePsiCertificate."
        f"W{args.tile_width}D{args.max_depth}G{args.tiles_per_stage}."
    )
    replay_module = BASE + "ButheSparsePsiReplay"
    build = Path(".lake/build/lib/lean")
    sparse_block, _ = compile_module(
        BASE + "ButheSparsePsiBlocks",
        [path_for(build, BASE + "CompactThetaPilot", ".olean")],
        args.memory,
    )
    previous, _ = compile_module(
        replay_module,
        [sparse_block, path_for(build, BASE + "ButheSegmentPsiStage22A", ".olean")],
        args.memory,
    )
    module = replay_module
    head, proof = "segmentPsiStage22AState", "segmentPsiStage22AVerified"
    point = START
    stage = 1
    while point <= args.target:
        if args.stages is not None and stage > args.stages:
            return
        unit = prefix + f"Stage{stage:04d}"
        content, point, head, proof = stage_source(module, point, head, proof, stage, args)
        generate(path_for(Path("."), unit, ".lean"), content)
        tick = time.monotonic()
        previous, status = compile_module(unit, [previous], args.memory)
        print(f"{status} {unit} through x<{point} in {time.monotonic()-tick:.2f}s", flush=True)
        module = unit
        stage += 1

    unit = prefix + f"Complete{args.target}"
    generate(path_for(Path("."), unit, ".lean"), complete_source(module, head, proof, args.target))
    compile_module(unit, [previous], args.memory)
    print(f"Checked psiBand_sparse_{args.target} with terminal carry at {point}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", type=int, default=1 << 23, help="included right endpoint")
    parser.add_argument("--tile-width", type=int, default=65536)
    parser.add_argument("--max-depth", type=int, default=6, help="start with blocks of length 8 × 2^k")
    parser.add_argument("--tiles-per-stage", type=int, default=4)
    parser.add_argument("--stages", type=int, help="stop after this many checked stages")
    parser.add_argument("--memory", type=int, default=7168, help="Lean memory limit in MiB")
    args = parser.parse_args()
    if not START <= args.target <= TOP:
        parser.error(f"target must lie in [{START}, {TOP}]")
    if not 8 <= args.tile_width <= (1 << 18) or args.tile_width % 8:
        parser.error("tile width must be a multiple of 8 at most 262144")
    if not 0 <= args.max_depth <= 12 or not 1 <= args.tiles_per_stage <= 16:
        parser.error("max depth must lie in [0, 12] and tiles per stage in [1, 16]")

    os.chdir(Path(__file__).resolve().parent.parent)
    Path(".lake").mkdir(exist_ok=True)
    with Path(".lake/sparse-psi.lock").open("w") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            sys.exit("A sparse ψ replay is already running")
        run(args)


if __name__ == "__main__":
    main()
