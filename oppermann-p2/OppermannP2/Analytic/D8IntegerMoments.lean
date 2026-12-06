import OppermannP2.Analytic.D8AffineMoments
import OppermannP2.Analytic.BrunBudget

/-! The integer square root and upward-rounded derivative used by the
D8 replay. Clearing the denominator leaves a checkable slope condition. -/

namespace OppermannP2.D8IntegerMoments

open Real LegendreP2
open D8AffineMoments (rounded_tangent_upper)

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 400000

/-- The lower integer endpoint of the principal square root. -/
def intercept (scale total weighted : ℕ) : ℕ := Nat.sqrt (scale*total*weighted)

/-- The first derivative in the common score-weight increment. -/
def slope (scale total count weighted plain : ℕ) : ℕ :=
  Elementary.up (scale*(count*weighted+total*plain)) (2*intercept scale total weighted)

/-- Rounded intercept and slope dominate the true root at every
nonnegative increment. The argument uses the same integer expressions
as the directed affine replay. -/
theorem root_le {scale total count weighted plain : ℕ} {x : ℝ}
    (live : 0 < intercept scale total weighted) (xn : 0 ≤ x) :
    √(((scale:ℝ)*total+(scale:ℝ)*count*x)*((weighted:ℝ)+plain*x)) ≤
      (intercept scale total weighted:ℝ)+1+(slope scale total count weighted plain:ℝ)*x := by
  let I := intercept scale total weighted
  let W := slope scale total count weighted plain
  have nn : 0 < scale*total*weighted := by
    by_contra! z
    have zero := Nat.eq_zero_of_le_zero z
    simp [intercept, zero] at live
  have sc : 0 < (scale:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by intro h; simp [h] at nn))
  have tn : 0 < (total:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by intro h; simp [h] at nn))
  have wn : 0 < (weighted:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by intro h; simp [h] at nn))
  have below : (I:ℝ)^2 ≤ (scale:ℝ)*total*weighted := by
    exact_mod_cast Nat.sqrt_le' (scale*total*weighted)
  have above : (scale:ℝ)*total*weighted ≤ ((I:ℝ)+1)^2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' (scale*total*weighted)).le
  have ceilWord : scale*(count*weighted+total*plain) ≤ 2*I*W := by
    have pos : 0 < 2*I := Nat.mul_pos (by decide) live
    exact (ceilDiv_le_iff_le_mul pos).mp (show
      (scale*(count*weighted+total*plain) ⌈/⌉ (2*I)) ≤ W from le_rfl)
  have move := (show (scale:ℝ)*(count*weighted+total*plain) ≤ 2*I*W by exact_mod_cast ceilWord)
  exact rounded_tangent_upper (mul_pos sc tn) wn (mul_nonneg sc.le (Nat.cast_nonneg _))
    (Nat.cast_nonneg _) xn (Nat.cast_pos.mpr live) (by positivity) below above (by
      linarith only [move, show (scale:ℝ)*(count*weighted+total*plain)=
        (scale:ℝ)*count*weighted+((scale:ℝ)*total)*plain by ring])

/-- A parity track increments the score weight by twice the displacement.
The rounded affine root multiplied by a D6 exponential is convex
under the integer slope guard checked by the replay. -/
theorem affine_price_convex {inter rise : ℕ} {rate : ℝ}
    (decay : 3*log 2/32 ≤ rate) (room : 4*rise*3200 ≤ 207*inter) :
    ConvexOn ℝ (Set.Ici 0) (fun x => ((inter:ℝ)+2*rise*x)*exp (-rate*x)) := by
  have rateLower : (207:ℝ)/3200 ≤ rate := by linarith only [Real.log_two_gt_d9, decay]
  have pos : 0 < rate := by linarith
  have cast : 4*(rise:ℝ)*3200 ≤ 207*inter := by exact_mod_cast room
  have scaled := mul_le_mul_of_nonneg_right rateLower (Nat.cast_nonneg inter)
  exact D9Terminal.convexOn_affine_decay (by positivity) pos (by linarith only [cast, scaled])

#print axioms root_le
#print axioms affine_price_convex

end
end OppermannP2.D8IntegerMoments
