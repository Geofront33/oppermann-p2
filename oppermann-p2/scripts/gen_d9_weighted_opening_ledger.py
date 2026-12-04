#!/usr/bin/env python3
"""Propose a compact, individually priced weighted ledger for one quarter score."""

import argparse
from collections import defaultdict
import gzip
import json
from pathlib import Path
from textwrap import dedent

from gen_d9_cutoff333_band import write_source
from gen_d9_power_registry import lean_source, packed_source
from gen_terminal_1837_spatial import exponents, power_word
from gen_terminal_bands import ANALYTIC


def requested_powers(a, i, r, mode, shift):
    if mode == 0:
        exponent = 8*(i+r)-a
        return (4*exponent, 8*exponent)
    p, t = (i, r) if mode in (2, 4) else (r, i)
    j = p if mode in (1, 2) else shift
    u, v, w = exponents(a, p, t, j)
    values = (4*u, v, w, 32*(j-p))
    return values + ((-4*j,) if mode == 4 else ())


def export_methods(path, a, height, first, split):
    shapes = defaultdict(list)
    registry = {}
    with gzip.open(path, "rt") as stream:
        for line in stream:
            i, level, r, mode, shift, *_ = map(int, line.split())
            if 45+2*(r+i) <= height:
                continue
            shape = mode+8*shift
            shapes[i].append(shape)
            for q in requested_powers(a, i, r, mode, shift):
                registry[q] = power_word(q, 32)
    bits = max(code.bit_length() for row in shapes.values() for code in row)
    packed = [sum(code << (bits*k) for k, code in enumerate(shapes[i])) for i in range(first, split)]
    return registry, bits, packed


def source(readout, bits, packed, height, tag):
    a,z = readout["score"], readout["cutoff"]
    charges = readout["charges"]
    left, split = charges[0][0], charges[-1][0]+1
    bit_count = split-left
    early_limit = (height-45)//2+1
    sharp = readout.get("lag_factors", "ordinary") == "both"
    geometry = "D9CoarseWeightedSharpGeometry" if sharp else "D9CoarseWeightedGeometry"
    marked_word = "sharpWeightedMarkedWordWithEarly" if sharp else "weightedMarkedWordWithEarly"
    marked_sound = "sharp_weighted_marked_sound" if sharp else "weighted_marked_sound"
    if readout.get("separate_norms"):
        geometry = "D9CoarseWeightedShiftedHeight"
        marked_word = "shiftedWeightedMarkedWordWithEarly"
        marked_sound = "shifted_weighted_marked_sound"
    rows = ",\n  ".join(map(hex, packed))
    groups = []
    total = 0
    for k in range(0, len(charges), 6):
        group = charges[k:k+6]
        first = group[0][0]
        count = len(group)
        amount = sum(row[2] for row in group)
        last = first+count
        previous = f"through{first}" if k else "(by simp only [Ico_self,sum_empty])"
        groups.append(dedent(f"""
        private theorem chunk{first} : ((List.range' {first} {count}).map weightedDebit).sum={amount} := by
          decide +kernel

        private theorem through{last} : (∑ i∈Ico {left} {last},weightedDebit i)={total+amount} :=
          @UnitPairs282.append_credit weightedDebit {left} {first} {count} {total} {amount}
            (by decide) {previous} chunk{first}
        """))
        total += amount
    if total != readout["spatial"]:
        raise ValueError("inconsistent spatial charge")
    proofs = "".join(groups)
    return f"""import OppermannP2.Analytic.{geometry}
import OppermannP2.Analytic.D9CoarseProfileSpatial
import OppermannP2.Analytic.D9CoarseProfiles{tag}
import OppermannP2.Analytic.D9TerminalNumbers{tag}
import OppermannP2.Analytic.D9PackedPowerBank{tag}
import OppermannP2.Analytic.D9UnitPairs282

/-! Checked weighted rectangles for the height-{height} ledger. -/

namespace OppermannP2.D9Terminal.H{tag}

open Finset Real BrunBudget D9CoarseProfile
open BrunMarkedAdapter (sieveSign)
open HighMarkedRosser (upperModuli weight)
open HalfTable (halfTableVolume)
open LegendreP2.DyadicPrimeMass (Theta4)
open LegendreP2.DyadicBlockMachine.PriceWords (supportWord)
open private levelsData from OppermannP2.Analytic.D9CoarseLevels{tag}

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 50000

private def methods : Array ℕ := #[
  {rows}]

private def code (i r : ℕ) : ℕ :=
  ((methods[i-{left}]?.getD 0) >>> ({bits}*r)) % 2^{bits}

private def skip (i : ℕ) : ℕ := min (lastBit (level i)+1) ({early_limit}-i)

private def decode (c : ℕ) : Method :=
  let p : Powers := ⟨0,0,0,0⟩
  match c%8 with
  | 1 => .d6 false p
  | 2 => .d6 true p
  | 3 => .ordinary (c/8) p
  | 4 => .prime (c/8) p 0
  | _ => .direct 0 0

private def shape (i r : ℕ) : Method :=
  (if r<skip i then .early else decode (code i (r-skip i))).legalShape i r {a}

private def method (i r : ℕ) : Method := (shape i r).withPrice Registry{tag}.packedPrice i r {a}

private theorem method_valid (i r : ℕ) : (method i r).valid i r {a} := by
  unfold method
  rw [Method.withPrice_eq Registry{tag}.packedPrice_eq]
  exact Method.valid_with_registry Registry{tag}.checked Registry{tag}.lookup (Method.legalShape_valid ..)

private theorem method_early {{i r : ℕ}} (inside : r<skip i) : method i r=.early := by
  have fit : 43+2*(r+i)+2 ≤ {a}/4 := by
    have bound := inside.trans_le (min_le_right (lastBit (level i)+1) ({early_limit}-i))
    omega
  simp [method,shape,inside,Method.legalShape,fit,Method.withPrice]

noncomputable def weightedDebit (i : ℕ) : ℕ :=
  {marked_word} anchor i (level i) (skip i)
    (supportWord physicalProfile ((level i+3)/4) (level i)) (method i)

private theorem levels_lower : levelsData.toList.all (fun j => decide (9≤j)) = true := by decide +kernel

private theorem level_lower {{i : ℕ}} (hi : i∈Ico {left} {split}) : 9 ≤ level i := by
  have lt : i-{left} < levelsData.size := by
    have bounds := mem_Ico.mp hi
    have size : levelsData.size={bit_count} := by decide
    omega
  unfold level
  rw [Array.getElem?_eq_getElem lt]
  have member : levelsData.toList[i-{left}]?=some levelsData[i-{left}] := by
    rw [Array.getElem?_toList,Array.getElem?_eq_getElem lt]
  exact of_decide_eq_true (List.all_eq_true.mp levels_lower _ (List.mem_of_getElem? member))

theorem weightedDebit_sound {{n A i : ℕ}} (theta : Theta4) (hn : 1999 ≤ n)
    (side : A=n^2 ∨ A=n*(n+1)) (height : (2:ℕ)^{a}≤(n^2+2*n)^4) (hi : i∈Ico {left} {split}) :
    |halfTentRectangle n A (upperModuli {z} (level i)) (primesInBit anchor i) sieveSign (weight anchor.mark)| ≤
      value (weightedDebit i)*halfTableVolume n {z} := by
  unfold weightedDebit
  rw [{marked_word}_eq (skip:=skip i) (methods:=method i)
      (show skip i≤lastBit (level i)+1 from min_le_left _ _) (fun _ h => method_early h)]
  apply {marked_sound} theta (by decide) hn side height (show i∈anchor.bits from hi)
    (by have := (mem_Ico.mp hi).1; omega) (level_lower hi)
  · intro r hr
    have live : r<(level i+3)/4-2 := by
      have bit := (mem_Icc.mp hr).2
      have lower := level_lower hi
      unfold lastBit at bit
      omega
    exact modulus_count anchor (by decide) live (by omega : level i≤4*((level i+3)/4))
      physicalProfile (fun _ lo up => physical_support theta lo up (profile_level_fit i))
  · intro r _
    exact method_valid i r

{proofs}

theorem weightedDebit_total : (∑ i∈Ico {left} {split},weightedDebit i)={total} := through{split}

#print axioms weightedDebit_sound
#print axioms weightedDebit_total

end OppermannP2.D9Terminal.H{tag}
"""


def verified_source(data, tag, readout_tag, past):
    a,z,y = (data[k] for k in ("score", "cutoff", "trim"))
    split = data["charges"][-1][0]+1
    rough, harmonic, spatial, late, refund = (data[k] for k in ("rough", "harmonic", "spatial", "late", "refund"))
    return f"""import OppermannP2.Analytic.D9WeightedLedger{tag}
import OppermannP2.Analytic.D9WeightedPairs{readout_tag}

/-! The weighted cutoff-{z} opening at quarter score {a}. -/

namespace OppermannP2.D9Terminal.H{readout_tag}

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open OppermannP2.D9Terminal.H{tag} (weightedDebit weightedDebit_sound weightedDebit_total)
open HalfTable (scale halfTableVolume)
open HalfTable.Packed (expandQuarter)
open HalfTable.Packed.TerminalCutoff{z} (table_sound)
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private theorem rough_eq : rough {a} = {rough} := by decide +kernel
private theorem top_eq : top {a} = {late} := by decide +kernel

theorem weighted_verified_score_{a} {{n : ℕ}} (lo : 2^{a}≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^{a+1}) : HoldsAt n := by
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by decide : 4*96≤{a})).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^{a}≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^{a+1} := by rw [←window_x]; exact hi.le
  have initial : {rough} ≤ scale-expandQuarter physical false (scoreOffset {a}) :=
    (rough_checked (by decide : {a}<{past})).trans rough_eq |>.ge
  have top_bound := (top_checked (by decide : {a}<{past})).trans_eq top_eq
  have margin : (0:ℤ) < (({rough}*initialWord {a+1} {y}/scale:ℕ):ℤ) -
      (({harmonic}+{spatial}+{late}:ℕ):ℤ) - dyadicSquareDebit {a} {z} scale+{refund} := by decide +kernel
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:={a})
    (J:={a+1}) (z:={z}) (Y:={y}) («width»:=28913) (offset:=scoreOffset {a}) (split:={split})
    (F:={refund}) (B:={rough}) (H:={harmonic}) (S:={spatial}) (T:={late})
    theta hn (by decide) (by decide) lower upper (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) harmonic weightedDebit
    (fun _ _ => table_sound large (by decide) lo) ?_ ?_
    initial harmonic_exact.le weightedDebit_total.le top_bound margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc ({z}/4) (({y}-1)/4) := by
      obtain ⟨l,r⟩ := mem_Ico.mp inside
      exact mem_Icc.mpr ⟨l,by omega⟩
    exact D9Terminal.one_mark theta (by decide) (by decide) (by decide) inAll (level_fit i)
      snapshot_checked (weightedDebit_sound theta hn side lower inside)
  · intro A hA
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have npos : 0<n := by omega
    have left : 1≤A := by
      rcases side with rfl|rfl
      · exact show 0<n^2 by positivity
      · exact show 0<n*(n+1) by positivity
    exact refund{a} large left lo (by decide)

#print axioms weighted_verified_score_{a}

end OppermannP2.D9Terminal.H{readout_tag}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("readout", type=Path)
    parser.add_argument("--tag")
    parser.add_argument("--readout-tag")
    parser.add_argument("--past", type=int)
    parser.add_argument("--sequential-powers", action="store_true")
    parser.add_argument("--only-ledger", action="store_true")
    args = parser.parse_args()
    data = json.loads(args.readout.read_text())
    opening = json.loads((args.archive / "opening.json").read_text())
    height = opening["height"]
    a,z = data["score"], data["cutoff"]
    tag = args.tag or str(height)
    readout_tag = args.readout_tag or tag
    past = args.past or (2483 if a == 2480 and tag == "620" else a+1)
    if data.get("lag_factors", "ordinary") not in ("ordinary", "both"):
        raise ValueError("the checked pricing supports the ordinary or both sharper factors")
    if data.get("separate_norms") and data.get("lag_factors") != "both":
        raise ValueError("separate squared norms require both sharp lag factors")
    first, split = data["charges"][0][0], data["charges"][-1][0]+1
    history, bits, packed = export_methods(args.archive / "methods.tsv.gz", a, height, first, split)
    write_source(ANALYTIC / f"BrunPowerRegistry{tag}.lean", lean_source(tag, history))
    write_source(ANALYTIC / f"D9PackedPowerBank{tag}.lean", packed_source(tag, history, args.sequential_powers))
    template = (ANALYTIC / "D9CoarseProfiles673.lean").read_text()
    template = template.replace("673", readout_tag).replace("282", str(z)).replace("i-70", f"i-{first}")
    write_source(ANALYTIC / f"D9CoarseProfiles{readout_tag}.lean", template)
    ledger = source(data, bits, packed, height, tag)
    if readout_tag != tag:
        ledger = ledger.replace(f"D9CoarseProfiles{tag}", f"D9CoarseProfiles{readout_tag}")
        ledger = ledger.replace(f"D9TerminalNumbers{tag}", f"D9TerminalNumbers{readout_tag}")
        ledger = ledger.replace(f"D9CoarseLevels{tag}", f"D9CoarseLevels{readout_tag}")
        ledger = ledger.replace("open Finset Real BrunBudget D9CoarseProfile",
            f"open Finset Real BrunBudget D9CoarseProfile OppermannP2.D9Terminal.H{readout_tag}")
    write_source(ANALYTIC / f"D9WeightedLedger{tag}.lean", ledger)
    if not args.only_ledger:
        verified = verified_source(data, tag, readout_tag, past)
        if tag == "620":
            verified = verified.replace(f"weighted_verified_score_{a}", "weighted_verified_score")
        write_source(ANALYTIC / f"D9WeightedVerified{tag}.lean", verified)


if __name__ == "__main__":
    main()
