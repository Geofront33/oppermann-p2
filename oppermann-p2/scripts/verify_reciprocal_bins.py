#!/usr/bin/env python3
"""Replay the ordered finite reciprocal-prime discrepancy in Lean."""

import argparse
from dataclasses import dataclass
import fcntl
import os
from pathlib import Path
import subprocess
import sys
import time

sys.dont_write_bytecode = True
from verify_compact_theta import BASE, compile_module, generate, path_for


START = 3268999
STOP = 1 << 28
BUDGET = 2048000000  # 0.00005 on the scale 4096 * 10**10
EXIT_BUDGET = 409600000  # 0.00001 on the same scale
NAMESPACE = "OppermannP2.ButheTransfer.ReciprocalBins"


@dataclass(frozen=True)
class Tile:
    origin: int
    width: int
    bins: tuple[tuple[int, int], ...]


def tiles(stop, capacity):
    point = START
    while point < stop:
        origin = point + 1
        bins = []
        while point < stop:
            length = min(stop - point, (point + 1) // 8192)
            if point + length - origin + 1 > capacity:
                break
            depth = ((length + 7) // 8 - 1).bit_length()
            bins.append((length, depth))
            point += length
        if not bins:
            raise ValueError(f"A bin starting at {point + 1} exceeds the tile capacity")
        yield Tile(origin, point - origin + 1, tuple(bins))


def stage_source(module, number, batch, previous, proof):
    header = [
        f"import {module}",
        "",
        f"namespace {NAMESPACE}",
        "",
        "set_option Elab.async false",
        "set_option compiler.relaxedMetaCheck true",
        "set_option maxRecDepth 40000",
        "set_option maxHeartbeats 0",
        "set_option exponentiation.threshold 1000000",
        "",
    ]
    if number == 1:
        header += [
            f"def reciprocalStart : Carry := Carry.start {START}",
            f"theorem reciprocalStart_valid : reciprocalStart.Correct {START} {BUDGET} :=",
            "  Carry.start_sound (by decide +kernel) (by decide)",
            "",
        ]
    for index, tile in enumerate(batch):
        name = f"reciprocal{number:04d}_{index}"
        boxes = "[" + ", ".join(f"({length},{depth})" for length, depth in tile.bins) + "]"
        header.append(
            f"checkedReciprocalTile {name} after {previous} from {proof} at {tile.origin} width {tile.width}"
            f", {START}, {BUDGET} using {boxes}"
        )
        previous, proof = name, f"{name}_valid"
    header += ["", f"end {NAMESPACE}", ""]
    return "\n".join(header), previous, proof


def terminal_source(module, previous, proof, stop):
    result = f"""import {module}

namespace {NAMESPACE}

theorem reciprocalThrough{stop} {{x y : ℝ}}
    (lo : ({START}:ℝ) ≤ x) (ordered : x ≤ y) (hi : y ≤ {stop}) :
    LegendreP2.DusartReduction.D y-LegendreP2.DusartReduction.D x ≤ 0.00005 := by
  have last : {previous}.point = {stop} := by decide +kernel
  have lastReal : ({previous}.point:ℝ) = ({stop}:ℝ) := by exact_mod_cast last
  have b := {proof}.differences x y lo ordered (lastReal ▸ hi)
  change (40960000000000:ℝ)*_ ≤ ({BUDGET}:ℝ) at b
  linarith only [b]

#print axioms reciprocalThrough{stop}
"""
    if stop == STOP:
        result += f"""
theorem reciprocalExit{{x : ℝ}} (lo : ({START}:ℝ) ≤ x) (hi : x ≤ {stop}) :
    LegendreP2.DusartReduction.D ({stop}:ℝ)-LegendreP2.DusartReduction.D x ≤ 0.00001 := by
  have last : {previous}.point = {stop} := by decide +kernel
  have lastReal : ({previous}.point:ℝ) = ({stop}:ℝ) := by exact_mod_cast last
  have bound := Carry.endpoint_difference (exit:={EXIT_BUDGET}) (by decide) {proof}
    (by decide +kernel) (by decide +kernel) lo (lastReal ▸ hi)
  rw [lastReal] at bound
  change (40960000000000:ℝ)*_ ≤ ({EXIT_BUDGET}:ℝ) at bound
  linarith only [bound]

#print axioms reciprocalExit

theorem reciprocalAbsoluteLate{{x y : ℝ}} (lo_x : (2:ℝ)^25 ≤ x) (hi_x : x ≤ {stop})
    (lo_y : (2:ℝ)^25 ≤ y) (hi_y : y ≤ {stop}) :
    |LegendreP2.DusartReduction.D y-LegendreP2.DusartReduction.D x| ≤ 0.00005 := by
  have last : {previous}.point = {stop} := by decide +kernel
  have lastReal : ({previous}.point:ℝ) = ({stop}:ℝ) := by exact_mod_cast last
  have cap (t : ℝ) (h : (2:ℝ)^25 ≤ t) : ({START}:ℝ) ≤ t := (by norm_num : ({START}:ℝ) ≤ 2^25).trans h
  have bound := Carry.absolute_late (rangeWord:={BUDGET}) (by decide) {proof} (by decide +kernel)
    (cap _ lo_x) (cap _ lo_y) (by norm_num [lateCut] at lo_x ⊢; exact lo_x)
    (by norm_num [lateCut] at lo_y ⊢; exact lo_y)
    (lastReal ▸ hi_x) (lastReal ▸ hi_y)
  exact bound.trans (by norm_num [OppermannP2.ExplicitChebyshevButhe.logDen])

#print axioms reciprocalAbsoluteLate
"""
    return result + f"\nend {NAMESPACE}\n"


def run(args):
    build = Path(".lake/build/lib/lean")
    root = Path(".")
    module = BASE + "ButheReciprocalReplay"
    previous_output = path_for(build, module, ".olean")
    previous, proof = "reciprocalStart", "reciprocalStart_valid"
    destination = BASE + f"ReciprocalCertificate.T{args.tile_width}G{args.tiles_per_stage}."
    sibling = (Path.cwd().parent / "legendre-p2/lean/.lake/build/lib/lean").resolve()
    lake_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    lean_path = os.pathsep.join((str(sibling), lake_path))
    all_tiles = list(tiles(args.target, args.tile_width))
    if args.tail_tiles_per_stage is None:
        schedules = [(0, len(all_tiles), args.tiles_per_stage, "Stage")]
    else:
        prefix = args.reuse_stages * args.tiles_per_stage
        if prefix > len(all_tiles):
            raise ValueError("The reuse prefix has more tiles than the requested range")
        schedules = [
            (0, prefix, args.tiles_per_stage, "Stage"),
            (prefix, len(all_tiles), args.tail_tiles_per_stage, f"Tail{args.tail_tiles_per_stage}Stage"),
        ]
    batches = ((begin, min(begin+size, stop), label) for start, stop, size, label in schedules
               for begin in range(start, stop, size))
    for number, (begin, end, label) in enumerate(batches, 1):
        if args.stages is not None and number > args.stages:
            return
        batch = all_tiles[begin:end]
        name = destination + f"{label}{number:04d}"
        source, previous, proof = stage_source(module, number, batch, previous, proof)
        generate(path_for(root, name, ".lean"), source)
        started = time.monotonic()
        previous_output, status = compile_module(name, [previous_output], args.memory, lean_path)
        final_point = batch[-1].origin + batch[-1].width - 1
        print(f"{status} {name} through {final_point} in {time.monotonic() - started:.2f}s", flush=True)
        module = name
    name = destination + f"Complete{args.target}"
    generate(path_for(root, name, ".lean"), terminal_source(module, previous, proof, args.target))
    compile_module(name, [previous_output], args.memory, lean_path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", type=int, default=STOP)
    parser.add_argument("--tile-width", type=int, default=131072)
    parser.add_argument("--tiles-per-stage", type=int, default=4)
    parser.add_argument("--reuse-stages", type=int, default=0,
                        help="keep this many stages at the original tile count")
    parser.add_argument("--tail-tiles-per-stage", type=int,
                        help="group the remaining tiles into larger checkpoints")
    parser.add_argument("--stages", type=int)
    parser.add_argument("--memory", type=int, default=8500)
    args = parser.parse_args()
    if not START < args.target <= STOP:
        parser.error(f"target must lie in [{START + 1}, {STOP}]")
    if args.tile_width < max(1, args.target // 8192) or args.tiles_per_stage < 1:
        parser.error("tile capacity must fit a bin and stages must contain at least one tile")
    if args.reuse_stages < 0 or (args.tail_tiles_per_stage is not None and args.tail_tiles_per_stage < 1):
        parser.error("stage counts must be positive and the reuse prefix must be nonnegative")
    os.chdir(Path(__file__).resolve().parent.parent)
    with Path(".lake/reciprocal-bins.lock").open("w") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            sys.exit("A reciprocal-bin replay is already running")
        run(args)


if __name__ == "__main__":
    main()
