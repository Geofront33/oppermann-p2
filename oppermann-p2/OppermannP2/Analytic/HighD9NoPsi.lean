import OppermannP2.Analytic.HighMarkedSpatialNoPsi
import OppermannP2.Analytic.CompactThetaVerified
import OppermannP2.Analytic.TailA8NoPsiNumbers
import OppermannP2.HalfTableRepricedPacked

/-! The high D9 height band with the integrated prime prices in both replays. -/

namespace OppermannP2.HighD9NoPsi

open Finset DyadicBandNoPairs SievePointwise
open HalfTable (scale halfTableVolume quarterPrefix Bounds)
open HalfTable.Packed (read replayQuarter replayQuarter_sound)
open LegendreP2.Rosser.Groups.VectorWords (Words)
open HighMarkedHarmonicNoPsi (mainWord spatialDebit)
open private window_x from OppermannP2.DyadicBandNoPairs

set_option exponentiation.threshold 20000
set_option maxRecDepth 16000

abbrev roughBound : ℕ := 8781116881022
abbrev topBound : ℕ := 15682183844
abbrev harmonicBound : ℕ := 8439821820698
abbrev markBound : ℕ := 8456745246602

theorem margin_eq :
    ((roughBound*initial 14372/scale:ℕ):ℤ)-((markBound+topBound:ℕ):ℤ)-1=318311167 := by
  norm_num [roughBound,initial,scale,Y,markBound,topBound]

private theorem large_of_height {n : ℕ} (lo : 2^3592 ≤ (n+1)^2-1) : (2:ℕ)^48 ≤ n := by
  apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 3592).mp lo))
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by decide)

theorem holdsAt_of_tables {n : ℕ} (lo : 2^3592 ≤ (n+1)^2-1) (hi : (n+1)^2-1 < 2^3593)
    {table : HalfTable.Table} (physical : ∀ A : ℕ, Bounds offset n A DyadicBandNoPairs.width (quarterPrefix Z) table)
    {snapshot : Words} (analytic : TailA8Repriced.NoFinitePsi.run 1440=some snapshot)
    (rough : roughBound ≤ scale-table false offset) (top : topLaneAt offset table ≤ topBound)
    (harmonic : (∑ i ∈ Ico 359 1745,mainWord snapshot i) ≤ harmonicBound) : HoldsAt n := by
  have enough : 1999 ≤ n := (by decide : 1999 ≤ 2^48).trans (large_of_height lo)
  have rawScore : 2^14368 ≤ ((n+1)^2-1)^4 := (quarter_score_le_iff _ 3592).mpr lo
  have score : 2^14368 ≤ (n^2+2*n)^4 := by rwa [←window_x]
  have hiScore : ((n+1)^2-1)^4 ≤ 2^14372 := by
    rw [show (14372:ℕ)=3593*4 by decide,pow_mul]
    exact Nat.pow_le_pow_left hi.le 4
  have square : dyadicSquareDebit 14368 Z scale=1 := by
    norm_num [dyadicSquareDebit,Nat.ceilDiv_eq_add_pred_div,scale,Z]
  have positive : 0<((roughBound*initial 14372/scale:ℕ):ℤ)-((markBound+topBound:ℕ):ℤ)-1 := by
    rw [margin_eq]
    decide
  have theta := CompactThetaCount.theta4
  refine holdsAt_of_score_data theta enough (by decide) (by decide) square score hiScore
    (fun A _ => physical A) rough top positive ?_
  intro A member
  have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using member
  have bill := HighMarkedHarmonicNoPsi.analytic_marks_at TailPrimeInputsRH.rh theta analytic harmonic
    (h:=3592) (Or.inr (Or.inr (Or.inr rfl))) enough side score
  have amount : spatialDebit 3592+harmonicBound=markBound := by decide
  change (scale:ℝ)*markMass n A Z split ≤ ((spatialDebit 3592+harmonicBound:ℕ):ℝ)*Y*
    halfTableVolume n Z at bill
  rwa [amount] at bill

theorem holdsAt_of_replays {n : ℕ} (lo : 2^3592 ≤ (n+1)^2-1) (hi : (n+1)^2-1 < 2^3593)
    {r : HalfTable.Packed.Rows} (digital : replayQuarter DyadicBandNoPairs.width 14432 1348 0=some r)
    {snapshot : Words} (analytic : TailA8Repriced.NoFinitePsi.run 1440=some snapshot)
    (rough : roughBound ≤ scale-read r false offset) (top : topLaneAt offset (read r) ≤ topBound)
    (harmonic : (∑ i ∈ Ico 359 1745,mainWord snapshot i) ≤ harmonicBound) : HoldsAt n := by
  have score := (quarter_score_le_iff ((n+1)^2-1) 3592).mpr lo
  have before : 2^14364 ≤ ((n+1)^2-1)^4 := (by decide : 2^14364 ≤ (2:ℕ)^14368).trans score
  exact holdsAt_of_tables lo hi
    (fun _ => replayQuarter_sound (large_of_height lo) (by decide) before (by decide) (by decide) digital)
    analytic rough top harmonic

#print axioms margin_eq
#print axioms holdsAt_of_tables
#print axioms holdsAt_of_replays

end OppermannP2.HighD9NoPsi
