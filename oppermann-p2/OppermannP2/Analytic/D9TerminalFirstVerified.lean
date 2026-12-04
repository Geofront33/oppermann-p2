import OppermannP2.Analytic.D9TerminalFirstMargin
import OppermannP2.Analytic.D9TerminalFirstNumbers
import OppermannP2.Analytic.D9TerminalSpatialData1837

/-! Both half-interval witnesses throughout the first terminal D9 band. -/

namespace OppermannP2.D9TerminalFirst

open Finset
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option exponentiation.threshold 18000
set_option maxRecDepth 60000

private theorem spatial_level_eq (i : ℕ) : spatialLevel i = level i := rfl

theorem verified_height {n h : ℕ} (first : 1837 ≤ h) (last : h < 1860)
    (lo : 2^h ≤ (n+1)^2-1) (hi : (n+1)^2-1 < 2^(h+1)) : HoldsAt n := by
  have large : 1999 ≤ n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n h).mp lo))
    exact (by decide : 1999^2 ≤ (2:ℕ)^22).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have height : 2^(4*h) ≤ (n^2+2*n)^4 := by
    rw [←window_x]
    exact (quarter_score_le_iff _ h).mpr lo
  refine holdsAt_of_readouts (harmonic:=8416194992152) (spatialTotal:=spatialLimit h) first last lo hi
    (spatialAt h) ?_ harmonic_exact.le ?_ (positive_height first last)
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    simpa only [spatial_level_eq,primesInBit] using
      rectangle_word CompactThetaCount.theta4 large side first height inside
  · by_cases early : h<1849
    · simpa only [spatialLimit,ite_eq_left early] using spatialAt_total_early early
    · simpa only [spatialLimit,ite_eq_right early] using spatialAt_total_late (le_of_not_gt early)

theorem verified {n : ℕ} (lo : 2^1837 ≤ (n+1)^2-1) (hi : (n+1)^2-1 < 2^1860) : HoldsAt n := by
  let X := (n+1)^2-1
  let h := X.log2
  have xpos : 0<X := (Nat.two_pow_pos 1837).trans_le lo
  have base : 2^h ≤ X := Nat.log2_self_le xpos.ne'
  have cap : X < 2^(h+1) := @Nat.lt_log2_self X
  have first : 1837≤h := by
    by_contra! small
    exact (lo.trans_lt (cap.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).false
  have last : h<1860 := by
    by_contra! upper
    exact ((Nat.pow_le_pow_right (by decide) upper).trans_lt (base.trans_lt hi)).false
  exact verified_height first last base cap

theorem verified_integer {n : ℕ} (lo : Nat.sqrt (2^1837) ≤ n) (hi : n < Nat.sqrt (2^1860)) : HoldsAt n := by
  obtain ⟨lower,upper⟩ := (binary_height_iff n 1837 1860).mpr ⟨lo,hi⟩
  exact verified lower upper

#print axioms verified
#print axioms verified_integer

end OppermannP2.D9TerminalFirst
