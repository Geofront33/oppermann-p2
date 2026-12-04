#!/usr/bin/env python3
"""Emit the shared address prefixes and Lean sources for the mixed H590 plan."""

import json
from pathlib import Path
import subprocess
import sys

from gen_d9_cutoff333_band import write_source
from gen_terminal_bands import ANALYTIC, PROJECT


def height_tag(score):
    height, quarter = divmod(score, 4)
    label = ("", "Quarter", "Half", "ThreeQuarter")[quarter]
    return f"{height}{label}Mixed"


def addresses_source(addresses):
    definitions = "\n".join(
        f"def take{score} (i : ℕ) : ℕ := #[{', '.join(map(str, prefix))}][i]?.getD 0"
        for score, prefix in sorted(addresses.items()))
    return f"""import OppermannP2.Analytic.D9WeightedRefund590MixedReceipts

/-! The three common physical refund address prefixes of the H590 plan. -/

namespace OppermannP2.D9Terminal.H590Analytic

{definitions}

end OppermannP2.D9Terminal.H590Analytic
"""


def refund_source(band, rows, tag):
    a, trim, address = band["a"], band["y"], band["right_anchor"]
    cols = max(cols for cols, _ in rows)
    delta = a + 1 - trim - 1208
    low = 77062170577 * 1153 * (696 + delta) // (trim * 696)
    if delta < 0 or address > a or low != band["F_low"] or low + band["F_physical"] != band["F"]:
        raise ValueError(f"Incorrect mixed refund plan at score {a}")
    lines = [f"""import OppermannP2.Analytic.D9WeightedRefund590MixedAddresses

/-! Directed repricing on the shared physical address {address}. -/

namespace OppermannP2.D9Terminal.H{tag}

open Finset LegendreP2 SievePointwise
open HalfTable (scale halfTableVolume)
open DyadicPrimeMass (boundary)
open UnitPairs282 (append_credit)

set_option Elab.async false
set_option maxRecDepth 80000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def selected (i : ℕ) : ℕ :=
  UnitComplement.rowCredit 256 70 {address} {a+1} {trim} (min {cols} (H590Analytic.take{address} i)) i"""]
    total = 0
    prior = "(by simp only [Ico_self,sum_empty])"
    for start in range(0, len(rows), 4):
        chunk = rows[start:start+4]
        count = len(chunk)
        value = sum(credit for _, credit in chunk)
        lines.append(f"""private theorem chunk{start} : ((List.range' {start} {count}).map selected).sum={value} := by
  decide +kernel

private theorem paid{start+count} : (∑ i∈Ico 0 {start+count},selected i)={total+value} :=
  @append_credit selected 0 {start} {count} {total} {value} (by decide) {prior} chunk{start}""")
        total += value
        prior = f"paid{start+count}"
    if total != band["F_physical"]:
        raise ValueError(f"Incorrect physical refund at score {a}")
    lines.append(f"""theorem refund{a} {{n A J : ℕ}} (large : 2^48≤n) (one : 1≤A) (side : A=n^2 ∨ A=n*(n+1))
    (height : 2^{a}≤((n+1)^2-1)^4) (higher : {a+1}≤J) :
    ({band['F']}:ℝ)*{trim}*halfTableVolume n 256 ≤
      (scale:ℝ)*∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund J {trim} m := by
  have low := (Nat.pow_le_pow_right (by decide) (by decide : 2360≤{a})).trans height
  have physical := (Nat.pow_le_pow_right (by decide) (by decide : {address}≤{a})).trans height
  have here := H590Analytic.mixed_refund_from_prefix (a:={address}) (J₀:={a+1}) (Y:={trim}) (δ:={delta})
    (rows:={len(rows)}) (cols:={cols}) (G:={total}) large one side low physical (by decide)
    (by decide) (by decide) (by decide) (by decide) higher H590Analytic.take{address} {prior}.ge
  simpa only [show 77062170577*1153*(696+{delta})/({trim}*696)+{total} = ({band['F']}:ℕ) by decide,
    Nat.cast_ofNat] using here

#print axioms refund{a}

end OppermannP2.D9Terminal.H{tag}""")
    return "\n\n".join(lines) + "\n"


def chain_source(tags):
    result = f"H{tags[-1]}.weighted_verified_band"
    for tag in reversed(tags[:-1]):
        result = f"(joinQuarterBands H{tag}.weighted_verified_band\n      {result})"
    return "\n".join(f"import OppermannP2.Analytic.D9WeightedBand{tag}" for tag in tags) + f"""

namespace OppermannP2.D9Terminal

private theorem joinQuarterBands {{a b c : ℕ}}
    (left : ∀ {{n : ℕ}}, 2^a ≤ ((n+1)^2-1)^4 → ((n+1)^2-1)^4 < 2^b → HoldsAt n)
    (right : ∀ {{n : ℕ}}, 2^b ≤ ((n+1)^2-1)^4 → ((n+1)^2-1)^4 < 2^c → HoldsAt n)
    {{n : ℕ}} (lo : 2^a ≤ ((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4 < 2^c) : HoldsAt n := by
  by_cases before : ((n+1)^2-1)^4 < 2^b
  · exact left lo before
  · exact right (le_of_not_gt before) hi

theorem weighted_2371_through2418 {{n : ℕ}}
    (lo : 2^2371 ≤ ((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4 < 2^2418) : HoldsAt n :=
  {result} lo hi

#print axioms weighted_2371_through2418

end OppermannP2.D9Terminal
"""


def main():
    scripts = Path(__file__).resolve().parent
    archive = PROJECT / "data/d9-dual-quarter282/scouting/sharp-weighted"
    bands = json.loads((archive / "before610-mixed-refund-optimized-chain.json").read_text())["right_or_diagonal"]["chain"]
    addresses, tags = {}, []
    past = 2371
    for band in bands:
        a, address = band["a"], band["right_anchor"]
        if a != past or not band["with_diag"]:
            raise ValueError(f"Unexpected mixed band at score {a}")
        receipts = archive / band["receipt"]
        rows = json.loads((receipts / "physical-receipt.json").read_text())
        prefix = [count for count, _ in rows]
        if prefix != addresses.setdefault(address, prefix):
            raise ValueError(f"Different prefix at the shared physical address {address}")
        tag = height_tag(a)
        tags.append(tag)
        readout = receipts / f"checked-profile-{a}.json"
        endpoint_path = receipts / "common-physical-endpoints.json"
        past = band["stop"]
        subprocess.run([sys.executable, "-B", scripts / "gen_d9_weighted_opening_readouts.py",
                        receipts, readout, "--stop-score", str(past), "--tag", tag], check=True)
        subprocess.run([sys.executable, "-B", scripts / "gen_d9_weighted_opening_ledger.py",
                        receipts, readout, "--tag", tag, "--only-ledger"], check=True)
        write_source(ANALYTIC / f"D9WeightedPairs{tag}.lean", refund_source(band, rows, tag))
        subprocess.run([sys.executable, "-B", scripts / "gen_d9_sharp_quarter_band.py",
                        readout, endpoint_path, tag, str(past)], check=True)
    if past != 2418 or set(addresses) != {2371, 2390, 2400}:
        raise ValueError("Unexpected mixed plan coverage or physical address")
    write_source(ANALYTIC / "D9WeightedRefund590MixedAddresses.lean", addresses_source(addresses))
    write_source(ANALYTIC / "D9WeightedBand59275Through6045.lean", chain_source(tags))


if __name__ == "__main__":
    main()
