#!/usr/bin/env python3
"""Compress the first half row's refined-stage witnesses into a decision tree."""

import argparse
import csv
from pathlib import Path


def branch(runs, indent):
    if len(runs) == 1:
        return f"{indent}{runs[0][1]}"
    mid = len(runs)//2
    front = branch(runs[:mid], indent+"  ")
    back = branch(runs[mid:], indent+"  ")
    return f"{indent}if k < {runs[mid][0]} then\n{front}\n{indent}else\n{back}"


def check_module(start, length):
    proofs = []

    def checked(first, size):
        name = f"segment{first}_{size}"
        if size <= 32:
            proof = "by decide +kernel"
        else:
            left_size = size//2
            right_size = size-left_size
            left = checked(first,left_size)
            right = checked(first+left_size,right_size)
            proof = (f"\n  check_join (start := {first}) (left := {left_size}) (right := {right_size})\n"
                     f"    {left} {right}")
        proofs.append(f"private theorem {name} : check {first} {size} = true := {proof}")
        return name

    final = checked(start,length)
    return "\n\n".join([
        "import OppermannP2.HalfJointFirstClampedRefinedQuotes",
        "namespace OppermannP2.HalfJoint.FirstClamped.RefinedQuotes",
        "set_option Elab.async false\nset_option maxRecDepth 50000\nset_option maxHeartbeats 0",
        *proofs,
        f"theorem checked_{start}_{length} : check {start} {length} = true := {final}",
        "end OppermannP2.HalfJoint.FirstClamped.RefinedQuotes\n",
    ])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witnesses", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--checks", type=Path)
    parser.add_argument("--start", type=int, default=2048)
    parser.add_argument("--length", type=int, default=12792-2048)
    args = parser.parse_args()
    runs = []
    with args.witnesses.open(newline="") as witness_file:
        rows = [tuple(map(int, fields)) for fields in csv.reader(witness_file)]
    if len(rows) != 12792-2048:
        raise ValueError("incomplete refined witness vector")
    for k, (score, stage, option, address, raw, fee) in enumerate(rows, start=2048):
        level = 2048+4*stage if stage <= 320 else 3328+64*(stage-320)
        if (k != score or not 0 <= stage <= 351 or option != 0 or
                address != 4*((k+12728+4)//4) or level > min(k,6732) or
                fee != (max(raw,0)+12791)//12792):
            raise ValueError(f"invalid refined witness at score {k}")
        if not runs or runs[-1][1] != stage:
            runs.append((k,stage))
    args.output.write_text("""import Mathlib.Data.Nat.Basic

namespace OppermannP2.HalfJoint.FirstClamped.Refined

/-- A proposed stage at each score, using the first aligned address. -/
def pickedStage (k : ℕ) : ℕ :=
"""+branch(runs,"  ")+"\n\nend OppermannP2.HalfJoint.FirstClamped.Refined\n")
    if args.checks is not None:
        if not 2048 <= args.start < args.start+args.length <= 12792:
            parser.error("the requested check must fit within the first row")
        args.checks.write_text(check_module(args.start,args.length))


if __name__ == "__main__":
    main()
