import OppermannP2.Analytic.D9TerminalPairs
import OppermannP2.HalfTableHighD3Stages.MiddleQuarter472
import OppermannP2.HalfTableHighReadout
import OppermannP2.Analytic.SchoenfeldSieveInputs
import OppermannP2.Analytic.CompactThetaVerified

/-! Two later D3 checkpoints suffice for the least-prime refund at height 1074. -/

namespace OppermannP2.D9Terminal.H1074.Raised

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (Table Bounds scale halfTableVolume quarterPrefix)
open HalfTable.Packed
open HalfTable.Packed.HighReadout
open DyadicPrimeMass (boundary)
open LegendreP2.FiniteSieve.SimdWords (digit digit_drop drop)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private def cutoff (leftEnd : ℕ) : ℕ := if leftEnd ≤ 464 then 464 else 496

private noncomputable def physical (cut : ℕ) : Rows :=
  if cut = 464 then MiddleQuarter408.row56 else MiddleQuarter472.row24

private def lower464 : ℕ := packedLowerTail% MiddleQuarter408.row56, 5938
private def lower496 : ℕ := packedLowerTail% MiddleQuarter472.row24, 5938

private def lowerTail (cut : ℕ) : ℕ := if cut = 464 then lower464 else lower496

private def readout (cut : ℕ) : Table :=
  fun _ s => digit (lowerTail cut) ((s+3)/4-5938)

private theorem lowerTail_checked (cut : ℕ) : drop (lane (physical cut) false) 5938 = lowerTail cut := by
  unfold physical lowerTail
  split <;> rfl

private theorem credit_read_eq {height step J cols : ℕ} (h : height ≤ 1081) (pos : 0 < step) :
    creditAt cutoff (fun cut => expandQuarter (physical cut)) 434 step height J 2116 8 cols =
      creditAt cutoff readout 434 step height J 2116 8 cols := by
  apply creditAt_congr _ _ _ pos
  intro i _ j _ _
  let tile := gridBox 434 step i j
  have room : 5938 ≤ (tile.address (offset height)+3)/4 := by
    unfold tile QuarterRectangle.address gridBox endScore offset
    dsimp
    omega
  change expandQuarter (physical (cutoff tile.leftEnd)) false (tile.address (offset height)) =
    readout (cutoff tile.leftEnd) false (tile.address (offset height))
  simp only [readout, ←lowerTail_checked, digit_drop, Nat.add_sub_of_le room,
    expandQuarter, HalfTable.Packed.read]

private theorem credit_early :
    creditAt cutoff (fun cut => expandQuarter (physical cut)) 434 24 1074 4300 2116 8 16 =
      103621389437 := by
  rw [credit_read_eq (by decide) (by decide), creditAt_by_rows _ _ _ _ _ _ _ _ (by decide)]
  decide +kernel

private theorem credit_late :
    creditAt cutoff (fun cut => expandQuarter (physical cut)) 434 8 1081 4328 2116 8 47 =
      119282186150 := by
  rw [credit_read_eq (by decide) (by decide), creditAt_by_rows _ _ _ _ _ _ _ _ (by decide)]
  decide +kernel

private theorem table_from_seed {n A a len : ℕ} {words : Rows}
    (large : 2^48 ≤ n) (master : a ≤ 14432) (height : 2^a ≤ ((n+1)^2-1)^4)
    (replay : runQuarter4 7229 88 len HighQuarterSeed.output = some words) :
    Bounds (2*(14432-a)+16) n A 28913 (quarterPrefix (88+len)) (expandQuarter words) := by
  have seed := seed_bounds (left:=A) (a:=a) (K:=28913) (master:=14432) (first:=0)
    large master height (by decide) (Nat.zero_le _) HighSeed.seedChecked
  rw [←HalfTable.smallPrefix_seed le_rfl (by decide : 12 ≤ CompletePrimes.limit)] at seed
  have small := runSmall_sound (start:=56) (steps:=296) le_rfl seed HighSmall352.through
  rw [show 56+296=352 by decide, HalfTable.smallWide_join] at small
  have selected := selectRows_sound (e:=7228) small
  rw [HighQuarterSeed.selected] at selected
  exact runQuarter4_sound (start:=88) (count:=len) (by decide) selected replay

private theorem table_at {n A height i : ℕ}
    (large : 2^48 ≤ n) (master : 4 * height ≤ 14432)
    (score : 2^(4*height) ≤ ((n+1)^2-1)^4) :
    Bounds (offset height) n A 28913 (quarterPrefix (cutoff (endScore 434 i)))
      (expandQuarter (physical (cutoff (endScore 434 i)))) := by
  by_cases early : endScore 434 i ≤ 464
  · simpa [cutoff, early, physical, offset] using
      (table_from_seed (A:=A) (len:=376) large master score
        (runQuarter4_join 7229 88 320 56 _ _ _ MiddleQuarter408.seed_checked
          MiddleQuarter408.checked56))
  · simpa [cutoff, early, physical, offset] using
      (table_from_seed (A:=A) (len:=408) large master score
        (runQuarter4_join 7229 88 384 24 _ _ _ MiddleQuarter472.seed_checked
          MiddleQuarter472.checked24))

private theorem cutoff_enough (i : ℕ) (hi : i < 8) : endScore 434 i ≤ cutoff (endScore 434 i) := by
  unfold cutoff endScore
  split <;> omega

theorem refund_early {n A J : ℕ} (hn : 2^48 ≤ n) (hA : 1 ≤ A)
    (score : 2^4296 ≤ ((n+1)^2-1)^4) (cap : 4300 ≤ J) :
    (103621389437:ℝ)*2116*halfTableVolume n 434 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 434), halfTent n A m * refund (J:ℝ) 2116 m := by
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have sound := creditAt_sound (z:=434) (step:=24) (height:=1074) (J₀:=4300) (Y:=2116)
    (rows:=8) (cols:=16) CompactThetaCount.theta4 ratio hn2 hA (by decide) (by decide)
    (by decide) (by decide) cap cutoff (fun cut => expandQuarter (physical cut))
    cutoff_enough (fun _ _ => table_at hn (by decide) score)
  simpa only [credit_early, Nat.cast_ofNat] using sound

theorem refund_late {n A J : ℕ} (hn : 2^48 ≤ n) (hA : 1 ≤ A)
    (score : 2^4324 ≤ ((n+1)^2-1)^4) (cap : 4328 ≤ J) :
    (119282186150:ℝ)*2116*halfTableVolume n 434 ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 434), halfTent n A m * refund (J:ℝ) 2116 m := by
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 2^48).trans hn
  have ratio : QuarterVolumeRatio := SchoenfeldUpstream.quarterVolumeRatio_schoenfeld TailPrimeInputsRH.rh
  have sound := creditAt_sound (z:=434) (step:=8) (height:=1081) (J₀:=4328) (Y:=2116)
    (rows:=8) (cols:=47) CompactThetaCount.theta4 ratio hn2 hA (by decide) (by decide)
    (by decide) (by decide) cap cutoff (fun cut => expandQuarter (physical cut))
    cutoff_enough (fun _ _ => table_at hn (by decide) score)
  simpa only [credit_late, Nat.cast_ofNat] using sound

#print axioms refund_early
#print axioms refund_late

end OppermannP2.D9Terminal.H1074.Raised
