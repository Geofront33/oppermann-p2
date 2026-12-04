#!/usr/bin/env python3
"""Generate the 416 overlapping first-panel summaries and check them in Lean."""

import argparse
from struct import iter_unpack
from pathlib import Path

from gen_quadratic_compressed_tail_certificate import CUT, FIXTURE, PROJECT, literal, receipt


def rows_source(raw, budgets):
    remaining = receipt(raw, 1660, CUT)
    summaries = [remaining]
    for start in range(1656, -1, -4):
        extra = receipt(raw, start, start + 4)
        remaining = tuple(a + b for a, b in zip(extra, remaining))
        summaries.append(remaining)
    summaries.reverse()
    values = "\n".join(f"  ({literal(summary)},{budget}){',' if i < 415 else ''}"
                       for i, (summary, budget) in enumerate(zip(summaries, budgets, strict=True)))
    return f"""import OppermannP2.HalfTerminalQuadraticCompressedShared

/-! Check the overlapping prefixes by adding four new terms at each row. -/

namespace OppermannP2.HalfTerminalQuadratic.CompressedTail

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1500000

def rowLedgers : List (SharedMoments × ℕ) := [
{values}
]

theorem rowLedgers_length : rowLedgers.length=416 := by decide +kernel

def rowLedger (i : Fin 416) : SharedMoments × ℕ :=
  rowLedgers[i.val]'(by simpa only [rowLedgers_length] using i.isLt)

theorem left_series_checked :
    SharedMoments.checkSuffixes 6533 3467 4 raw 0 (rowLedgers.map Prod.fst)=true := by decide +kernel

theorem left_row_moment (i : Fin 416) :
    SharedMoments.sumFromAt 6533 raw (i.val*4) (3467-i.val*4)=(rowLedger i).1 := by
  have fits : i.val < rowLedgers.length := by
    simpa only [rowLedgers_length] using i.isLt
  have member : (rowLedgers.map Prod.fst)[i.val]?=some (rowLedger i).1 := by
    simp only [List.getElem?_map,List.getElem?_eq_getElem fits,Option.map_some,rowLedger]
  simpa only [Nat.zero_add] using SharedMoments.checkSuffixes_sound left_series_checked member

#print axioms left_row_moment

end OppermannP2.HalfTerminalQuadratic.CompressedTail
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=PROJECT / "OppermannP2/HalfTerminalQuadraticCompressedRows.lean")
    args = parser.parse_args()
    tape = PROJECT / FIXTURE
    raw = [word for (word,) in iter_unpack("<Q", tape.read_bytes())] + [0]
    budgets = [tuple(map(int, line.split())) for line in (tape.parent / "panel-budget.tsv").read_text().splitlines()]
    if len(raw) != 22504 or [row[0] for row in budgets] != list(range(29504, 31168, 4)):
        raise ValueError("fixture shape changed")
    args.output.write_text(rows_source(raw, [row[-2] for row in reversed(budgets)]))


if __name__ == "__main__":
    main()
