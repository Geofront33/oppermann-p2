module

public import LegendreP2.DyadicPrimeMass

@[expose] public section

namespace LegendreP2.DyadicPrimeMass
open Real Finset
noncomputable section

/-- The prime density used for a whole-bit score box in the support cost. -/
theorem full_box_density (theta : Theta4) {i : ℕ} (cut : 26≤(0.69:ℝ)*i) :
    ((block (4*i) (4*(i+1))).card:ℝ) ≤ 1.001*(2:ℝ)^i/(0.69*i) := by
  let A := (2:ℝ)^i
  let B := 2*A
  have pa : 0<A := by dsimp [A]; positivity
  have ab : A≤B := by dsimp [B]; linarith
  have two : (2:ℝ)≤A := by
    have one : 1 ≤ i := by
      by_contra! h
      have eqn : i = 0 := by omega
      norm_num [eqn] at cut
    simpa [A] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) one
  have ax : boundary (4*i)=A := by
    unfold boundary A
    push_cast
    field_simp
    rw [Real.rpow_natCast]
  have bx : boundary (4*(i+1))=B := by
    unfold boundary B A
    push_cast
    rw [show 4*((i:ℝ)+1)/4=i+1 by ring,←Nat.cast_add_one,Real.rpow_natCast,pow_succ,mul_comm]
  have lg : (0.69:ℝ)*i≤log A := by
    unfold A
    rw [Real.log_pow]
    nlinarith [mul_nonneg (Nat.cast_nonneg i : 0≤(i:ℝ)) (sub_nonneg.mpr Real.log_two_gt_d9.le)]
  have lA := cut.trans lg
  have lB := lA.trans (log_le_log pa ab)
  have Ea := (abs_le.mp (theta A two)).1
  have Eb := (abs_le.mp (theta B (two.trans ab))).2
  have boundA : 151.3*A/log A^4≤151.3*A/26^4 := by gcongr
  have boundB : 151.3*B/log B^4≤151.3*B/26^4 := by gcongr
  have upper : Chebyshev.theta B-Chebyshev.theta A≤1.001*A := by
    dsimp [B] at Eb boundB ⊢
    linarith only [Ea,Eb,boundA,boundB,pa]
  let S := block (4*i) (4*(i+1))
  let w := fun p:ℕ => if p.Prime then Real.log p else 0
  have cum (t : ℝ) : Chebyshev.theta t = ∑ p∈Icc 0 ⌊t⌋₊,w p := by
    rw [Chebyshev.theta_eq_sum_Icc,sum_filter]
  have eqn : (∑ p∈S,log p)=Chebyshev.theta B-Chebyshev.theta A := by
    simp only [cum,←sum_sdiff_eq_sub (Icc_subset_Icc_right (Nat.floor_mono ab) : Icc 0 ⌊A⌋₊ ⊆ Icc 0 ⌊B⌋₊)]
    have diff : Icc 0 ⌊B⌋₊ \ Icc 0 ⌊A⌋₊ = Ioc ⌊A⌋₊ ⌊B⌋₊ := by ext; simp [and_comm]
    rw [diff]
    simp only [S,block,ax,bx,sum_filter,w]
  have small : 4 < 4*i := by
    by_contra! h
    have g : (i:ℝ)≤1 := by exact_mod_cast (show i≤1 by omega)
    linarith
  have bound : (S.card:ℝ)*log A≤∑ p∈S,log p := by
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨_,le,_⟩ := (mem_block small (by omega)).mp hp
    rw [ax] at le
    exact log_le_log pa le
  apply (le_div_iff₀ (by linarith : 0<(0.69:ℝ)*i)).mpr
  exact (mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg _)).trans (bound.trans (eqn.le.trans upper))

end
end LegendreP2.DyadicPrimeMass
