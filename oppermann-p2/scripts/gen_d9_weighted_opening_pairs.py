#!/usr/bin/env python3
"""Emit sparse unit-pair checks for a weighted D9 ledger."""

import argparse
import json
from pathlib import Path

from gen_terminal_bands import LEAN


def panel(data):
    a, cutoff, trim = (data[k] for k in ("score", "cutoff", "trim"))
    rows = data["refund_rows"]
    last = max(i for i, (q, cols, refund) in enumerate(rows) if refund) + 1
    rows = rows[:last]
    if [row[0] for row in rows] != list(range(cutoff+1, cutoff+last+1)):
        raise ValueError("refund rows are not consecutive")
    cols = max(row[1] for row in rows)
    selected = ", ".join(str(row[1]) for row in rows)
    total = 0
    lines = [f"""
private def prefix{a} (i : ℕ) : ℕ := #[{selected}][i]?.getD 0
private def selected{a} (i : ℕ) : ℕ := rowCredit {cutoff} {a} {a+1} {trim} (min {cols} (prefix{a} i)) i
"""]
    for start in range(0, last, 4):
        part = rows[start:start+4]
        count = len(part)
        paid = sum(row[2] for row in part)
        end = start+count
        prior = f"paid{a}_{start}" if start else "(by simp only [Ico_self,sum_empty])"
        lines.append(f"""
private theorem chunk{a}_{start} : ((List.range' {start} {count}).map selected{a}).sum={paid} := by
  decide +kernel

private theorem paid{a}_{end} : (∑ i∈Ico 0 {end},selected{a} i)={total+paid} :=
  @UnitPairs282.append_credit selected{a} 0 {start} {count} {total} {paid} (by decide) {prior} chunk{a}_{start}
""")
        total += paid
    if total != data["refund"]:
        raise ValueError("incorrect refund total")
    lines.append(f"""
theorem refund{a} {{n A J : ℕ}} (hn : 2^48≤n) (hA : 1≤A)
    (height : 2^{a}≤((n+1)^2-1)^4) (higher : {a+1}≤J) :
    ({total}:ℝ)*{trim}*halfTableVolume n {cutoff} ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary {cutoff}),halfTent n A m*refund (J:ℝ) {trim} m :=
  @refund_from_read n A {cutoff} {a} {a+1} J {trim} {last} {cols} {total} hn hA height
    (by decide) (by decide) (by decide) (by decide) (by decide) higher (by
      have bound := prefix_credit_le {cutoff} {a} {a+1} {trim} {last} {cols} prefix{a}
      change (∑ i∈Ico 0 {last},selected{a} i) ≤ _ at bound
      rwa [paid{a}_{last}] at bound)

#print axioms refund{a}
""")
    return "".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("readouts", type=Path, nargs="+")
    parser.add_argument("--tag")
    args = parser.parse_args()
    readouts = [json.loads(path.read_text()) for path in args.readouts]
    tag = args.tag or str(readouts[0]["score"]//4)
    source = f"""import OppermannP2.Analytic.D9UnitPairsEarly

/-! Sparse unit cofactor refunds for a weighted opening. -/

namespace OppermannP2.D9Terminal.H{tag}

open Finset SievePointwise FineD9 UnitPairsEarly
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000
"""
    for data in readouts:
        source += panel(data)
    (LEAN / "Analytic" / f"D9WeightedPairs{tag}.lean").write_text(source + f"\nend OppermannP2.D9Terminal.H{tag}\n")


if __name__ == "__main__":
    main()
