import OppermannP2.Analytic.HighD9NoPsiVerified

/-! The same integrated tables at the adjacent lower binary height. -/

namespace OppermannP2.HighD9NoPsi

open Finset DyadicBandNoPairs SievePointwise
open HalfTable (scale halfTableVolume quarterPrefix Bounds)
open HalfTable.Packed (expandQuarter)
open HalfTable.Packed.HighD3QuarterStride (output table_sound)
open HighMarkedHarmonicNoPsi (exact_total snapshot_checked spatialDebit)
open private window_x from OppermannP2.DyadicBandNoPairs

set_option exponentiation.threshold 20000
set_option maxRecDepth 60000

abbrev lowerMarkBound : ℕ := 8459353410314

theorem lower_margin_eq :
    ((roughBound*initial 14368/scale:ℕ):ℤ)-((lowerMarkBound+topBound:ℕ):ℤ)-1=2683875510 := by
  norm_num [roughBound,initial,scale,Y,lowerMarkBound,topBound]

theorem lower_verified {n : ℕ} (lo : 2^3591 ≤ (n+1)^2-1) (hi : (n+1)^2-1 < 2^3592) :
    HoldsAt n := by
  have large : (2:ℕ)^48 ≤ n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 3591).mp lo))
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have enough : 1999 ≤ n := (by decide : 1999 ≤ 2^48).trans large
  have source : 2^14364 ≤ ((n+1)^2-1)^4 := (quarter_score_le_iff ((n+1)^2-1) 3591).mpr lo
  have score : 2^14364 ≤ (n^2+2*n)^4 := by rwa [←window_x]
  have upper : ((n+1)^2-1)^4 ≤ 2^14368 := by
    rw [show (14368:ℕ)=3592*4 by decide,pow_mul]
    exact Nat.pow_le_pow_left hi.le 4
  have square : dyadicSquareDebit 14364 Z scale=1 := by
    norm_num [dyadicSquareDebit,Nat.ceilDiv_eq_add_pred_div,scale,Z]
  have margin : 0<((roughBound*initial 14368/scale:ℕ):ℤ)-((lowerMarkBound+topBound:ℕ):ℤ)-1 := by
    rw [lower_margin_eq]
    decide
  have theta := CompactThetaCount.theta4
  refine holdsAt_of_score_data theta enough (by decide) (by decide) square score upper
    (fun _ _ => table_sound large source) rough_stride.ge top_stride.le margin ?_
  intro A member
  have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using member
  have bill := HighMarkedHarmonicNoPsi.analytic_marks_at TailPrimeInputsRH.rh theta snapshot_checked
    exact_total.le (h:=3591) (Or.inr (Or.inr (Or.inl rfl))) enough side score
  have amount : spatialDebit 3591+8439821820698=lowerMarkBound := by decide
  change (scale:ℝ)*markMass n A Z split ≤ ((spatialDebit 3591+8439821820698:ℕ):ℝ)*Y*
    halfTableVolume n Z at bill
  rwa [amount] at bill

#print axioms lower_margin_eq
#print axioms lower_verified

end OppermannP2.HighD9NoPsi
