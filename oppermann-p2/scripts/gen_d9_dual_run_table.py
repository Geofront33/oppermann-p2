#!/usr/bin/env python3
"""Emit kernel-checkable fast-share totals for one archived D9 run ledger."""

import argparse
import gzip
import json
from pathlib import Path
from struct import iter_unpack

from check_d9_dual_case import spatial_words
from gen_terminal_bands import ANALYTIC, PROJECT, Band


def check_table(band, shares):
    height = band.start
    first, stop = band.first_bit, band.split
    source = [f"""import OppermannP2.Analytic.D9RunDualReceipts
import OppermannP2.Analytic.D9RunTableFast{height}

namespace OppermannP2.D9Terminal.H{height}

open Finset BrunBudget D9CoarseProfile

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

def runFastSpatial (i : ℕ) : ℕ :=
  RunReceipt.fastSpatialWord Registry{height}.packedPrice anchor i (runReceipts i)

private def fastSpatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map runFastSpatial).sum

private theorem append_fast_cost {{start mid count x y : ℕ}} (left : start ≤ mid)
    (lower : x ≤ ∑ i∈Ico start mid,runFastSpatial i) (added : y ≤ fastSpatialGroup mid count) :
    x+y ≤ ∑ i∈Ico start (mid+count),runFastSpatial i := by
  rw [←sum_Ico_consecutive runFastSpatial left (Nat.le_add_right _ _)]
  apply Nat.add_le_add lower
  rw [←List.toFinset_range'_1,List.sum_toFinset _ List.nodup_range',←fastSpatialGroup]
  exact added
"""]
    total = 0
    for start in range(first, stop, 4):
        count = min(stop - start, 4)
        # Keep a small directed allowance between the scout and the kernel check.
        lower = max(0, sum(shares[i] for i in range(start, start + count)) - 100_000)
        previous = "(by simp only [Ico_self,sum_empty,le_refl])" if start == first else f"prefix{start}"
        source.extend([
            f"private theorem fast{start} : {lower} ≤ fastSpatialGroup {start} {count} := by decide +kernel",
            f"""private theorem prefix{start + count} : {total + lower} ≤ ∑ i∈Ico {first} {start + count},runFastSpatial i :=
  @append_fast_cost {first} {start} {count} {total} {lower} (by decide) {previous} fast{start}""",
        ])
        total += lower
    fast = total // 10_000_000 * 10_000_000
    source.append(f"""theorem runFastSpatial_total : {fast} ≤ ∑ i∈Ico {first} {stop},runFastSpatial i :=
  (by decide : {fast} ≤ {total}).trans prefix{stop}

#print axioms runFastSpatial_total

end OppermannP2.D9Terminal.H{height}
""")
    return "\n\n".join(source), fast, total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("height", type=int)
    parser.add_argument("profiles", type=Path, help="the checked CoarseProfileReplay directory")
    parser.add_argument("--output-dir", type=Path, default=ANALYTIC)
    parser.add_argument("--budget-output", type=Path)
    args = parser.parse_args()
    archive = PROJECT / "data/d9-wide" / str(args.height)
    config = json.loads((archive / "endpoints.json").read_text())
    if config["anchor"] != args.height:
        raise ValueError("the archived spatial anchor differs from the requested height")
    z = config["cutoff"]
    band = Band(args.height, config["endpoints"][-1]["stop"], z, config["trim"],
                config["refund_step"], z // 8 * 8 + 8 * config["refund_rows"])
    profiles = {
        i + 2: list(map(int, (args.profiles / f"CompactWidth1932Cutoff{z}Channel{i}.txt")
                        .read_text().splitlines()))
        for i in range(1, 14)
    }
    levels = dict(enumerate(
        (j for (j,) in iter_unpack("<H", (archive / "levels.bin").read_bytes())),
        band.first_bit,
    ))
    with gzip.open(archive / "methods.tsv.gz", "rt") as stream:
        methods = [tuple(map(int, line.split())) for line in stream]
    if any(levels.get(i) != j for i, j, *_ in methods):
        raise ValueError("the rectangle methods and marked levels differ")
    spatial, _, shares = spatial_words(band, profiles, methods, levels)
    if spatial != config["grouped_spatial"]:
        raise ValueError("the anchored ledger has changed")
    if set(shares) != set(range(band.first_bit, band.split)):
        raise ValueError("the spatial ledger does not cover every marked bit")
    source, fast, groups_cap = check_table(band, shares)
    output = args.output_dir / f"D9RunTableDual{args.height}.lean"
    budget = args.budget_output or archive / "checked-fast-budget.json"
    budget_text = json.dumps(dict(fast=fast, slow=config["spatial_cap"] - fast,
                                  calculated=sum(shares.values()), groups_cap=groups_cap), indent=2) + "\n"
    for target, content in ((output, source), (budget, budget_text)):
        if not target.is_file() or target.read_text() != content:
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(content)


if __name__ == "__main__":
    main()
