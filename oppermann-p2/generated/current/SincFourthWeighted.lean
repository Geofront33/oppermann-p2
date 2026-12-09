import SincFourthCollision
import SincFourthGcdBudget

/-! The actual fourth-power Fourier diagonal can be charged to a
single gcd moment on the physical short-axis support. -/

namespace OppermannP2.SincFourthDiagonal

open Finset
open SincFourthGcdBudget (clip gcdMoment gcd_moment_physical)
open SincFourthGcdMoment (pairTerm)

noncomputable section

def weightedCollision (S F G : Finset ℕ) (s : ℝ) : ℝ :=
  ∑ ab ∈ S ×ˢ S,
    (∑ kl ∈ (F ×ˢ G).filter (fun kl => kl.1*ab.2 = kl.2*ab.1), term (s*ab.1) kl.1) /
      ((ab.1:ℝ)*ab.2)

/-- Keep the actual frequency scale in the linear prefactor, using the
same clipping threshold in all columns. -/
theorem weighted_collision_le (S F G : Finset ℕ) {s L : ℝ} (sp : 0 < s) (lp : 0 < L)
    (threshold : (s*L)^3 ≤ 30) (positive : ∀ a ∈ S, 0 < a) :
    weightedCollision S F G s ≤ (s/3)*gcdMoment S L := by
  unfold weightedCollision gcdMoment
  rw [mul_sum]
  apply sum_le_sum
  intro ab hab
  let g : ℝ := ab.1.gcd ab.2
  let t := s*g
  let d : ℝ := (ab.1:ℝ)*ab.2
  have ap := positive ab.1 (mem_product.mp hab).1
  have t0 : 0 ≤ t := by unfold t g; positivity
  have clipLe : t^3/30 ≤ (g/L)^3 := by
    calc
      _ = (g/L)^3*((s*L)^3/30) := by
        unfold t
        field_simp [lp.ne']
      _ ≤ (g/L)^3*1 :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ (by norm_num : (0:ℝ)<30)).mpr (by simpa using threshold))
          (by unfold g; positivity)
      _ = _ := mul_one _
  have price : min (t/3) (t^4/90) = (t/3)*min 1 (t^3/30) := by
    rw [mul_comm (t/3),min_mul_of_nonneg _ _ (div_nonneg t0 (by norm_num))]
    congr 1 <;> ring
  have d0 : 0 ≤ d := by unfold d; positivity
  calc
    _ ≤ min (t/3) (t^4/90)/d :=
      div_le_div_of_nonneg_right (equal_frequency_sum F G ap sp) d0
    _ ≤ (t/3*clip L (ab.1.gcd ab.2))/d := by
      rw [price]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (min_le_min le_rfl clipLe) (div_nonneg t0 (by norm_num))) d0
    _ = _ := by dsimp [pairTerm,t,g,d]; ring

theorem weighted_collision_in_short_box (S F G : Finset ℕ) {N : ℕ} {s L Q : ℝ}
    (size : 2 ≤ N) (even : Even N) (hL : 512 ≤ L) (sp : 0 < s) (qp : 0 < Q)
    (threshold : (s*L)^3 ≤ 30) (physical : (N:ℝ)/L = 4/(30:ℝ)^(1/3:ℝ)*Q)
    (short : ∀ d ∈ S, N ≤ d ∧ d < 2*N ∧ Odd d) :
    weightedCollision S F G s ≤ (s/3)*min (2.8*Q^3) (0.55+0.061*min (Real.log N) (max 0 (Real.log Q))) := by
  have lp := (by norm_num : (0:ℝ)<512).trans_le hL
  have inside (d : ℕ) (hd : d ∈ S) : 0 < d := by have lo := (short d hd).1; omega
  exact (weighted_collision_le S F G sp lp threshold inside).trans
    (mul_le_mul_of_nonneg_left (gcd_moment_physical S size even hL qp physical short) (by positivity))

#print axioms weighted_collision_in_short_box

end
end OppermannP2.SincFourthDiagonal
