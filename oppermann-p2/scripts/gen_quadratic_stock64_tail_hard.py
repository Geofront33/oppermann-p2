#!/usr/bin/env python3
"""Reuse the verified eight-stage checkpoints to certify stock64 hard readouts."""

import argparse
from pathlib import Path


BASE = Path(__file__).resolve().parents[1] / "OppermannP2"
PARTS = "HalfTerminalQuadraticStock64TailHardParts"
PLATEAU_PARTS = "HalfTerminalQuadraticStock64TailHardPlateauParts"
FIRST, PAST, STRIDE = 264, 2337, 8
PLATEAU_FIRST, PLATEAU_STRIDE = 256, 32
NAMESPACE = "OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64"


def anchor(stage):
    base = stage // 64 * 64
    offset = stage - base
    if stage < 1216:
        prefix = f"HardReplay.Through{1600 + base}"
        base_proof = (f"ordinaryHard_scan (first:=0) (length:={base}) (by decide) "
                      f"(fun j _ => ordinary_active j) ordinaryHard_seed through{1600 + base}")
        if not offset:
            return f"{prefix}.output", base_proof
        after = f"HardReplay.Through{1600 + base + 64}"
        return f"{after}.words{offset}", (
            f"ordinaryHard_scan (first:={base}) (length:={offset}) (by decide) "
            f"(fun j _ => ordinary_active j) ({base_proof}) {after}.hardPrefix{offset}"
        )
    if stage == 2336:
        return "OrdinaryThrough2336.output", "OrdinaryThrough2336.agrees"
    prefix = f"OrdinaryThrough{base}"
    if not offset:
        return f"{prefix}.output", f"{prefix}.agrees"
    after = f"OrdinaryThrough{min(2336, base + 64)}"
    return f"{after}.words{offset}", (
        f"packedHardScan_sound (first:={base}) (length:={offset}) "
        f"{prefix}.agrees {after}.hardPrefix{offset}"
    )


def combine(theorems):
    if len(theorems) == 1:
        return theorems[0]
    middle = len(theorems) // 2
    return f"({combine(theorems[:middle])}).append ({combine(theorems[middle:])})"


def part_text(first, past):
    starts = list(range(first, past, STRIDE))
    early = sorted({s // 64 * 64 for s in starts if s < 1216})
    lines = [
        "import OppermannP2.HalfTerminalQuadraticStock64TailHardKernel",
        "",
        f"namespace {NAMESPACE}",
        "",
        "open Rebate800Initial",
        "set_option Elab.async false",
        "set_option maxRecDepth 70000",
        "set_option maxHeartbeats 0",
        "set_option exponentiation.threshold 10000000",
        "",
    ]
    if early:
        helpers = " ".join(f"through{1600 + s}" for s in early)
        lines += [f"open private {helpers} from OppermannP2.FiniteTerminalHard.OrdinaryThrough1216", ""]
    for stage in starts:
        end = min(stage + STRIDE, past)
        count = end - stage - 1
        words, agreement = anchor(stage)
        lines += [
            f"private theorem hard{stage} : HardStageRange {stage} {end} :=",
            f"  HardStageRange.of_check (first:={stage}) (count:={count}) (packed:={words})",
            f"    ({agreement}) (by decide +kernel)",
            "",
        ]
    lines += [
        f"theorem hard{first}To{past} : HardStageRange {first} {past} :=",
        f"  {combine([f'hard{s}' for s in starts])}",
        "",
        f"#print axioms hard{first}To{past}",
        "",
        f"end {NAMESPACE}",
        "",
    ]
    return "\n".join(lines)


def generate(base, shard_size):
    parts = base / PARTS
    parts.mkdir(parents=True, exist_ok=True)
    ranges = [(first, min(first + shard_size, PAST)) for first in range(FIRST, PAST, shard_size)]
    for first, past in ranges:
        (parts / f"Part{first}.lean").write_text(part_text(first, past))
    theorems = [f"hard{first}To{past}" for first, past in ranges]
    lines = [f"import OppermannP2.{PARTS}.Part{first}" for first, _ in ranges]
    lines += [
        "",
        f"namespace {NAMESPACE}",
        "",
        f"private theorem covered : HardStageRange {FIRST} {PAST} :=",
        f"  {combine(theorems)}",
        "",
        "theorem stockTailHardReadouts : TailHardReadouts :=",
        "  tailHardReadouts_of_windows (fun j lower upper => covered j lower (Nat.lt_succ_of_le upper))",
        "",
        "#print axioms stockTailHardReadouts",
        "",
        f"end {NAMESPACE}",
        "",
    ]
    (base / "HalfTerminalQuadraticStock64TailHard.lean").write_text("\n".join(lines))


def plateau_part_text(first, past, *, whole=False):
    starts = range(first, past, PLATEAU_STRIDE)
    ends = [min(start + PLATEAU_STRIDE, PAST - 1) for start in starts]
    stages = sorted({*starts, *ends})
    early = sorted({stage // 64 * 64 + 1600 for stage in stages if stage < 1216})
    lines = [
        "import OppermannP2.HalfTerminalQuadraticStock64TailHardPlateau", "",
        f"namespace {NAMESPACE}", "",
        "open Rebate800Initial", "set_option Elab.async false",
        "set_option maxRecDepth 70000", "set_option maxHeartbeats 0",
        "set_option exponentiation.threshold 10000000", "",
    ]
    if early:
        names = " ".join(f"through{stage}" for stage in early)
        lines += [f"open private {names} from OppermannP2.FiniteTerminalHard.OrdinaryThrough1216", ""]
    for start, stop in zip(starts, ends):
        length = min(start + PLATEAU_STRIDE, past) - start
        before, prev = anchor(start)
        after, following = anchor(stop)
        lines += [
            f"private theorem plateau{start} : HardPlateauRange {start} {start+length} :=",
            f"  HardPlateauRange.of_check (first:={start}) (last:={stop}) (length:={length})",
            f"    (leftWords:={before}) (rightWords:={after})",
            f"    ({prev}) ({following}) (by decide) (by decide +kernel)", "",
        ]
    name = f"plateau{first}To{past}"
    lines += [f"theorem {name} : HardPlateauRange {first} {past} :=",
              f"  {combine([f'plateau{stage}' for stage in starts])}", ""]
    if whole:
        lines += ["theorem stockTailHardReadoutsPlateau : TailHardReadouts :=",
                  f"  tailHardReadouts_of_plateaux {name}", "",
                  "#print axioms stockTailHardReadoutsPlateau"]
    else:
        lines.append(f"#print axioms {name}")
    lines += ["", f"end {NAMESPACE}", ""]
    return "\n".join(lines)


def generate_plateaux(base, shard_size):
    output = base / "HalfTerminalQuadraticStock64TailHardPlateauVerified.lean"
    ranges = [(first, min(first + shard_size, PAST)) for first in range(PLATEAU_FIRST, PAST, shard_size)]
    if len(ranges) == 1:
        base.mkdir(parents=True, exist_ok=True)
        output.write_text(plateau_part_text(*ranges[0], whole=True))
        return
    parts = base / PLATEAU_PARTS
    parts.mkdir(parents=True, exist_ok=True)
    for first, past in ranges:
        (parts / f"Part{first}.lean").write_text(plateau_part_text(first, past))
    theorems = [f"plateau{first}To{past}" for first, past in ranges]
    lines = [f"import OppermannP2.{PLATEAU_PARTS}.Part{first}" for first, _ in ranges]
    lines += ["", f"namespace {NAMESPACE}", "",
              "theorem stockTailHardReadoutsPlateau : TailHardReadouts :=",
              f"  tailHardReadouts_of_plateaux ({combine(theorems)})", "",
              "#print axioms stockTailHardReadoutsPlateau", "", f"end {NAMESPACE}", ""]
    output.write_text("\n".join(lines))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=BASE)
    parser.add_argument("--shard-size", type=int, default=128)
    parser.add_argument("--pilot", type=Path, help="write only the final eight-stage pilot")
    parser.add_argument("--plateaux", action="store_true", help="check exact words at both ends of each 32-stage plateau")
    args = parser.parse_args()
    if args.pilot:
        args.pilot.write_text(part_text(2328, PAST))
    elif args.plateaux:
        if args.shard_size <= 0 or args.shard_size % PLATEAU_STRIDE:
            parser.error("plateau shard size must be a positive multiple of 32")
        generate_plateaux(args.output, args.shard_size)
    elif args.shard_size <= 0 or args.shard_size % STRIDE:
        parser.error("shard size must be a positive multiple of eight")
    else:
        generate(args.output, args.shard_size)
