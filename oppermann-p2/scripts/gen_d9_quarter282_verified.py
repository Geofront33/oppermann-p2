#!/usr/bin/env python3
"""Emit the assembly and convex endpoint checks of one Z282 quarter-score band."""

import argparse
import json

from gen_d9_cutoff333_band import write_source
from gen_terminal_bands import ANALYTIC, PROJECT


def emit_verified(p, checked_fast):
    h, y, s, low, high = (p[k] for k in ("anchor", "trim", "split", "anchor_score", "stop_score"))
    start = p.get("start_score", low)
    total, slow, fast = (p[k] for k in ("spatial_cap", "slow", "fast"))
    harmonic, rounding = p["harmonic"], p["rounding"]
    room = p["reserve"]//1_000_000*1_000_000
    terminal = (y-1)//4+1
    top_lane = (2*(14432-(high-1))+19)//4+4*s+1
    header = f"""import OppermannP2.Analytic.D9RunTable{h}
import OppermannP2.Analytic.D9RunTableDual{h}
import OppermannP2.Analytic.D9TerminalNumbers{h}
import OppermannP2.Analytic.D9QuarterPairs{h}
import OppermannP2.Analytic.D9RunDualQuarterReceipts
import OppermannP2.HalfTableHighD3Monotone

/-! Quarter-score endpoint panels using one spatial ledger and the Z282 unit bank. -/

namespace OppermannP2.D9Terminal.H{h}

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff282 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers{h}
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=194) (runQuarter4_join 7229 88 192 2 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {{first a : ℕ}} (earlier : first≤a) (last : a<{high}) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {{first a : ℕ}} (known : {low}≤first) (earlier : first≤a)
    (last : a<{high}) :
    (∑ i∈Ico {s} {terminal},markedBitWords (expandQuarter physical) (scoreOffset a) 282 {y} i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:={top_lane}) (first:=first) (h:=a)
      (Y:={y}) (split:={s}) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private def spatialAt (a i : ℕ) : ℕ :=
  quarterSpatialWord (a-{low}) (runSpatial i-runFastSpatial i) (runFastSpatial i)

private theorem spatialAt_sound {{n A i a : ℕ}} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : {low}≤a)
    (score : (2:ℕ)^a≤(n^2+2*n)^4) (hi : i∈Ico 70 {s}) :
    |halfTentRectangle n A (upperModuli 282 (level i)) (primesInBit anchor i) sieveSign (weight {y})| ≤
      value (spatialAt a i)*halfTableVolume n 282 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_dual_quarter Registry{h}.checked Registry{h}.lookup Registry{h}.packedPrice
    Registry{h}.packedPrice_eq physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (a : ℕ) :
    ((∑ i∈Ico 70 {s},spatialAt a i:ℕ):ℝ) ≤
      ({slow}:ℝ)*quarterSlowRatio^(a-{low})+({fast}:ℝ)*quarterFastRatio^(a-{low})+{rounding} := by
  have cap : (∑ i∈Ico 70 {s},((runSpatial i-runFastSpatial i)+runFastSpatial i:ℕ))≤{total} := by
    calc
      _ = ∑ i∈Ico 70 {s},runSpatial i := by
        apply sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (RunReceipt.fastSpatialWord_le Registry{h}.packedPrice anchor i (runReceipts i))
      _ ≤ _ := runSpatial_total.le.trans (by decide)
  have paid : {fast} ≤ ∑ i∈Ico 70 {s},runFastSpatial i :=
    (by decide : {fast} ≤ {checked_fast}).trans runFastSpatial_total
  have charge := sum_quarterSpatialWord_le (Ico 70 {s}) (fun i => runSpatial i-runFastSpatial i)
    runFastSpatial (a-{low}) {total} {fast} cap paid
  norm_num [Nat.card_Ico] at charge
  rw [Nat.cast_sum]
  exact charge.trans (add_le_add le_rfl (by norm_num))"""
    sections = [header]
    for panel in p["panels"]:
        first, past, refund = (panel[k] for k in ("first", "stop", "refund"))
        b, t = panel["rough"], panel["late"]
        sections.append(f"""private theorem rough{first}_eq : rough {first} = {b} := by decide +kernel

private theorem top{first}_eq : top {first} = {t} := by decide +kernel

private theorem margin{first}_left :
    {room} < quarterEnvelopeMargin {b} {y} {low} {harmonic}
      {t} 1 {refund} {slow} {fast} {rounding} ({first-low}:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin{first}_right :
    {room} < quarterEnvelopeMargin {b} {y} {low} {harmonic}
      {t} 1 {refund} {slow} {fast} {rounding} ({past-1-low}:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]""")
    assemble = f"""private theorem verified_panel {{n a first past B T F : ℕ}}
    (anchorUsed : {low}≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤{high})
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*{y}*halfTableVolume n 282 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 282),
          halfTent n A m*refund (a+1:ℕ) {y} m)
    (leftMargin : ({room}:ℝ) < quarterEnvelopeMargin B {y} {low} {harmonic}
      T 1 F {slow} {fast} {rounding} (first-{low}:ℕ))
    (rightMargin : ({room}:ℝ) < quarterEnvelopeMargin B {y} {low} {harmonic}
      T 1 F {slow} {fast} {rounding} (past-1-{low}:ℕ)) : HoldsAt n := by
  have last : a<{high} := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show {low}≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit {low} 282 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:={y}) (anchor:={low})
    (l:=first) (h:=a) (u:=past-1) (harmonic:={harmonic}) (late:=T) (squares:=1)
    (refund:=F) (slow:={slow}) (fast:={fast}) (rounding:={rounding}) (reserve:={room}) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal (spatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<{room}).trans margin
  have square_cast : (dyadicSquareDebit a 282 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) {y}/scale:ℕ):ℤ) -
      (({harmonic}+(∑ i∈Ico 70 {s},spatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 282 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=282) (Y:={y}) («width»:=28913) (offset:=scoreOffset a) (split:={s})
    (F:=F) (B:=B) (H:={harmonic}) (S:=∑ i∈Ico 70 {s},spatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (spatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (282/4) (({y}-1)/4) := by
      obtain ⟨l,r⟩ := mem_Ico.mp inside
      exact mem_Icc.mpr ⟨l,by omega⟩
    exact D9Terminal.one_mark theta (by decide) (by decide) (by decide) inAll (level_fit i)
      snapshot_checked (spatialAt_sound hn side (anchorUsed.trans loHeight) lower inside)
  · intro A hA
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have npos : 0<n := by omega
    have left : 1≤A := by
      rcases side with rfl|rfl
      · exact show 0<n^2 by positivity
      · exact show 0<n*(n+1) by positivity
    exact credit A large left"""
    sections.append(assemble)
    checks = [f"""private theorem verified_score_cell {{n a : ℕ}} (first : {start}≤a) (last : a<{high})
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by"""]
    for k, panel in enumerate(p["panels"]):
        first, past, ref, f = (panel[k] for k in ("first", "stop", "refund_score", "refund"))
        b, t = panel["rough"], panel["late"]
        branch = k+1 < len(p["panels"])
        if branch:
            checks.append(f"  by_cases before{past} : a<{past}")
        leading = "  · " if branch else "  "
        checks.append(f"""{leading}refine verified_panel (first:={first}) (past:={past}) (B:={b}) (T:={t}) (F:={f})
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough{first}_eq top{first}_eq ?_ margin{first}_left margin{first}_right
    intro A large one
    exact refund{ref} large one ((Nat.pow_le_pow_right (by decide) (by omega : {ref}≤a)).trans lo) (by omega)"""
                      if branch else f"""{leading}refine verified_panel (first:={first}) (past:={past}) (B:={b}) (T:={t}) (F:={f})
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough{first}_eq top{first}_eq ?_ margin{first}_left margin{first}_right
  intro A large one
  exact refund{ref} large one ((Nat.pow_le_pow_right (by decide) (by omega : {ref}≤a)).trans lo) (by omega)""")
    sections.append("\n".join(checks))
    sections.append(f"""theorem verified_score {{n : ℕ}} (lo : 2^{start}≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^{high}) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms verified_score""")
    if low == start and high%4 == 0:
        sections.append(f"""theorem verified {{n : ℕ}} (lo : 2^{h}≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^{high//4}) : HoldsAt n := by
  apply verified_score ((quarter_score_le_iff _ {h}).mpr lo)
  rw [show {high}=({high//4}:ℕ)*4 by decide,pow_mul]
  exact Nat.pow_lt_pow_left hi (by decide)

#print axioms verified""")
    sections.append(f"end OppermannP2.D9Terminal.H{h}")
    return "\n\n".join(sections)+"\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("height", type=int)
    args = parser.parse_args()
    h = args.height
    archive = PROJECT / "data/d9-dual-quarter282" / str(h)
    p = json.loads((archive / "endpoints.json").read_text())
    checked_fast = json.loads((archive / "checked-fast-budget.json").read_text())["fast"]
    write_source(ANALYTIC / f"D9CoarseVerified{h}.lean", emit_verified(p, checked_fast))


if __name__ == "__main__":
    main()
