import CompleteSincCorrelation
import SincFourthSigned

/-! Use one Cauchy inequality on the whole truncated signed series.
Equal and unequal rational frequencies remain in the same quadratic
form, with the same two physical cutoffs. -/

namespace OppermannP2.CompleteSincCorrelation

open Finset Real
open SincSecondMode (normalizedMode normalizedMode_self sincSquare)
open SincFourthDiagonal (term signed_term_eq sameFrequency signedWeightedCollision
  signed_weighted_odd_columns_of_moment)
open SincFourthGcdBudget (gcdMoment gcd_moment_physical)
open scoped ComplexConjugate

noncomputable section

abbrev TaggedFrequency := ℕ × ℤ

def pairPhase (P : ℕ) (t r : ℝ) (stop : TaggedFrequency → ℕ) (q v : TaggedFrequency) : ℂ :=
  ∑ j ∈ Ico P (min (2*P) (min (stop q) (stop v))),
    cellMode t r q.2 q.1 j * conj (cellMode t r v.2 v.1 j)

def equal (q v : TaggedFrequency) : Prop := sameFrequency q.1 v.1 (q.2,v.2)

instance (q v : TaggedFrequency) : Decidable (equal q v) :=
  inferInstanceAs (Decidable (sameFrequency q.1 v.1 (q.2,v.2)))

def offCovariance (P : ℕ) (t r : ℝ) (S : Finset ℕ) (F : Finset ℤ)
    (stop : TaggedFrequency → ℕ) : ℝ :=
  ∑ q ∈ S ×ˢ F, ∑ v ∈ (S ×ˢ F).filter (fun v => ¬equal q v),
    ‖pairPhase P t r stop q v‖/((q.1:ℝ)*v.1)

private theorem same_point {t r : ℝ} (rp : 0 < r) {q v : TaggedFrequency}
    (hp : 0 < q.1) (hq : 0 < v.1) (collision : equal q v) (j : ℕ) :
    cellMode t r q.2 q.1 j * conj (cellMode t r v.2 v.1 j) =
      (term (2*oddCoordinate j/r*q.1) q.2.natAbs:ℂ) := by
  have ar : (q.1:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have br : (v.1:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have matchRatio : (q.2:ℝ)/q.1 = (v.2:ℝ)/v.1 := by
    apply (div_eq_div_iff ar br).mpr
    change q.2*(v.1:ℤ) = v.2*(q.1:ℤ) at collision
    exact_mod_cast collision
  have cellEq : cellMode t r q.2 q.1 j = cellMode t r v.2 v.1 j := by
    unfold cellMode
    simpa only [Int.cast_natCast] using congrArg (fun f : ℝ =>
      normalizedMode (t*f/oddCoordinate j) ((r/2)*f/oddCoordinate j)) matchRatio
  rw [←cellEq]
  unfold cellMode
  rw [normalizedMode_self]
  congr 1
  unfold sincSquare
  have mj : oddCoordinate j ≠ 0 := by unfold oddCoordinate; positivity
  have arg : π*((r/2)*((q.2:ℝ)/q.1)/oddCoordinate j) = π*(q.2:ℝ)/(2*oddCoordinate j/r*q.1) := by
    field_simp [rp.ne',mj,ar]
  simp only [Int.cast_natCast]
  rw [arg,←pow_mul]
  exact signed_term_eq _ _

private theorem diagonal_eq_per_column (S : Finset ℕ) (F : Finset ℤ) (s : ℝ) :
    (∑ q ∈ S ×ˢ F, ∑ v ∈ S ×ˢ F,
      if equal q v then term (s*q.1) q.2.natAbs/((q.1:ℝ)*v.1) else 0) =
      signedWeightedCollision S F F s := by
  unfold signedWeightedCollision
  simp only [sum_product,sum_filter,sum_div,ite_div,zero_div,equal]
  apply sum_congr rfl
  intro d _
  exact sum_comm

theorem diagonal_bound_of_moment (P : ℕ) (S : Finset ℕ) (F : Finset ℤ)
    (stop : TaggedFrequency → ℕ) {t r L B : ℝ} (rp : 0 < r) (lp : 0 < L)
    (B0 : 0 ≤ B) (threshold : (8*(P:ℝ)/r*L)^3 ≤ 30)
    (positive : ∀ d ∈ S, 0 < d) (nonzero : ∀ k ∈ F, k ≠ 0)
    (moment : gcdMoment S L ≤ B) :
    (∑ q ∈ S ×ˢ F, ∑ v ∈ S ×ˢ F, if equal q v then
      ‖pairPhase P t r stop q v‖/((q.1:ℝ)*v.1) else 0) ≤
      (2*(P:ℝ))^2/r*B := by
  let R := Ico P (2*P)
  let weight (q v : TaggedFrequency) (j : ℕ) := if equal q v then
    term (2*oddCoordinate j/r*q.1) q.2.natAbs / ((q.1:ℝ)*v.1) else 0
  have pos (q : TaggedFrequency) (hq : q ∈ S ×ˢ F) : 0 < q.1 :=
    positive _ (mem_product.mp hq).1
  calc
    _ ≤ ∑ q ∈ S ×ˢ F, ∑ v ∈ S ×ˢ F, ∑ j ∈ R, weight q v j := by
      apply sum_le_sum
      intro q hq
      apply sum_le_sum
      intro v hv
      by_cases h : equal q v
      · unfold pairPhase
        simp_rw [weight,ite_eq_left h,same_point rp (pos q hq) (pos v hv) h]
        rw [←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun _ _ => by unfold term; positivity),
          sum_div]
        exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (min_le_left _ _))
          (fun _ _ _ => by unfold term; positivity)
      · simp [weight,h]
    _ = ∑ j ∈ R, signedWeightedCollision S F F (2*oddCoordinate j/r) := by
      rw [sum_comm]
      simp_rw [sum_comm (s:=S ×ˢ F) (t:=R)]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      exact diagonal_eq_per_column S F (2*oddCoordinate j/r)
    _ ≤ _ := signed_weighted_odd_columns_of_moment R (fun _ => S) (fun _ => F) (fun _ => F)
      rp lp B0 threshold Subset.rfl (fun _ _ => positive) (fun _ _ => nonzero) (fun _ _ => moment)

theorem diagonal_bound (P N : ℕ) (S : Finset ℕ) (F : Finset ℤ) (stop : TaggedFrequency → ℕ)
    {t r L Q : ℝ} (rp : 0 < r) (size : 2 ≤ N) (even : Even N) (hL : 512 ≤ L) (qp : 0 < Q)
    (threshold : (8*(P:ℝ)/r*L)^3 ≤ 30) (physical : (N:ℝ)/L = 4/(30:ℝ)^(1/3:ℝ)*Q)
    (short : ∀ d ∈ S, N ≤ d ∧ d < 2*N ∧ Odd d) (nonzero : ∀ k ∈ F, k ≠ 0) :
    (∑ q ∈ S ×ˢ F, ∑ v ∈ S ×ˢ F, if equal q v then
      ‖pairPhase P t r stop q v‖/((q.1:ℝ)*v.1) else 0) ≤
      (2*(P:ℝ))^2/r*min (2.8*Q^3) (0.55+0.061*min (log N) (max 0 (log Q))) := by
  have ln : 0 ≤ log (N:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have inner : 0 ≤ min (log (N:ℝ)) (max 0 (log Q)) := le_min ln (le_max_left _ _)
  exact diagonal_bound_of_moment P S F stop rp (by linarith only [hL])
    (le_min (by positivity) (by linarith only [inner])) threshold
    (fun d hd => by have := (short d hd).1; omega) nonzero
    (gcd_moment_physical S size even hL qp physical short)

theorem truncated_square_of_diagonal {P : ℕ} {t r E D O : ℝ}
    (I S : Finset ℕ) (F : Finset ℤ) (stop : TaggedFrequency → ℕ)
    (a : ℕ → ℂ) (b : TaggedFrequency → ℂ)
    (long : I ⊆ Ico P (2*P)) (short : ∀ d ∈ S, 0 < d)
    (energy : (∑ m ∈ I, ‖a m‖^2) ≤ E) (coeff : ∀ q ∈ S ×ˢ F, ‖b q‖ ≤ 1/(q.1:ℝ))
    (diagonal : (∑ q ∈ S ×ˢ F, ∑ v ∈ S ×ˢ F, if equal q v then
      ‖pairPhase P t r stop q v‖/((q.1:ℝ)*v.1) else 0) ≤ D)
    (off : offCovariance P t r S F stop ≤ O) :
    ‖∑ j ∈ I, a j*∑ q ∈ S ×ˢ F, if j < stop q then b q*cellMode t r q.2 q.1 j else 0‖^2 ≤
      E*(D+O) := by
  let J := S ×ˢ F
  have cauchy := MonotoneGateCauchyAudit.gate_cauchy I J long a b stop (fun j q => cellMode t r q.2 q.1 j)
  change _ ≤ (∑ m ∈ I, ‖a m‖^2) *
    ∑ q ∈ J, ∑ v ∈ J, ‖b q‖*‖b v‖*‖pairPhase P t r stop q v‖ at cauchy
  let entry (q v : TaggedFrequency) := ‖pairPhase P t r stop q v‖/((q.1:ℝ)*v.1)
  have positive (q : TaggedFrequency) (hq : q ∈ J) : (0:ℝ) < q.1 :=
    Nat.cast_pos.mpr (short _ (mem_product.mp hq).1)
  have whole : (∑ q ∈ J, ∑ v ∈ J, entry q v) =
      (∑ q ∈ J, ∑ v ∈ J, if equal q v then entry q v else 0) + offCovariance P t r S F stop := by
    unfold offCovariance
    change _ = (∑ q ∈ J, ∑ v ∈ J, if equal q v then entry q v else 0) +
      ∑ q ∈ J, ∑ v ∈ J.filter (fun v => ¬equal q v), entry q v
    simp_rw [sum_filter]
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro q _
    rw [←sum_add_distrib]
    exact sum_congr rfl fun v _ => by by_cases h : equal q v <;> simp [h]
  have entry0 : 0 ≤ ∑ q ∈ J, ∑ v ∈ J, entry q v := by
    exact sum_nonneg fun q hq => sum_nonneg fun v hv =>
      div_nonneg (norm_nonneg _) (mul_nonneg (positive q hq).le (positive v hv).le)
  have bound : (∑ q ∈ J, ∑ v ∈ J, ‖b q‖*‖b v‖*‖pairPhase P t r stop q v‖) ≤
      ∑ q ∈ J, ∑ v ∈ J, entry q v := by
    apply sum_le_sum
    intro q hq
    apply sum_le_sum
    intro v hv
    refine (mul_le_mul_of_nonneg_right (mul_le_mul (coeff q hq) (coeff v hv)
      (norm_nonneg _) (by positivity)) (norm_nonneg _)).trans_eq ?_
    unfold entry
    ring
  have E0 := (sum_nonneg fun (m:ℕ) _ => sq_nonneg ‖a m‖).trans energy
  refine cauchy.trans ((mul_le_mul energy bound (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)
    E0).trans ?_)
  rw [whole]
  exact mul_le_mul_of_nonneg_left (add_le_add diagonal off) E0

theorem truncated_square {P N : ℕ} {t r L Q E O : ℝ}
    (I S : Finset ℕ) (F : Finset ℤ) (stop : TaggedFrequency → ℕ)
    (a : ℕ → ℂ) (b : TaggedFrequency → ℂ)
    (rp : 0 < r) (size : 2 ≤ N) (even : Even N) (hL : 512 ≤ L) (qp : 0 < Q)
    (threshold : (8*(P:ℝ)/r*L)^3 ≤ 30) (physical : (N:ℝ)/L = 4/(30:ℝ)^(1/3:ℝ)*Q)
    (long : I ⊆ Ico P (2*P)) (short : ∀ d ∈ S, N ≤ d ∧ d < 2*N ∧ Odd d) (nonzero : ∀ k ∈ F, k ≠ 0)
    (energy : (∑ m ∈ I, ‖a m‖^2) ≤ E) (coeff : ∀ q ∈ S ×ˢ F, ‖b q‖ ≤ 1/(q.1:ℝ))
    (off : offCovariance P t r S F stop ≤ O) :
    ‖∑ j ∈ I, a j*∑ q ∈ S ×ˢ F, if j < stop q then b q*cellMode t r q.2 q.1 j else 0‖^2 ≤
      E*((2*(P:ℝ))^2/r*min (2.8*Q^3) (0.55+0.061*min (log N) (max 0 (log Q)))+O) :=
  truncated_square_of_diagonal I S F stop a b long
    (fun d hd => by have := (short d hd).1; omega) energy coeff
    (diagonal_bound P N S F stop rp size even hL qp threshold physical short nonzero) off

#print axioms diagonal_bound
#print axioms diagonal_bound_of_moment
#print axioms truncated_square

end
end OppermannP2.CompleteSincCorrelation
