import OppermannP2.Analytic.ScoreSieveOddTent
import OppermannP2.Analytic.ScoreSieveTransport
import LegendreP2.NestedDivisors

/-! Exact signed divisor discrepancy of a hard score sieve. Each
ordinary modulus is the product of a prime sublist. -/

namespace OppermannP2.ScoreSieveHardExpansion

open Finset LegendreP2 NestedWeights NestedDivisors ScoreSieveAverage
open private factor prod_divides reciprocal_prod from LegendreP2.NestedDivisors
open scoped Classical

noncomputable section

def sign (terminal charge : ℕ → ℤ) (level : ℤ) (checked : Bool) (word : List ℕ) : ℝ :=
  coefficient (fun s p => s-charge p) (fun s p => terminal p < s) (fun _ => 1) level checked word

def remainder (width A mark : ℕ) (terminal charge : ℕ → ℤ) (level : ℤ)
    (checked : Bool) (ps : List ℕ) : ℝ :=
  ∑ word ∈ terms ps, sign terminal charge level checked word *
    ScoreSieveOddTent.discrepancy width A (mark*word.prod)

private theorem mark_indicator {mark m : ℕ} {word : List ℕ}
    (nd : word.Nodup) (prime : ∀ p ∈ word, p.Prime)
    (markSpec : mark=1 ∨ mark.Prime ∧ mark ∉ word) :
    divides m mark * (word.map (divides m)).prod = divides m (mark*word.prod) := by
  rcases markSpec with rfl | ⟨marked, separate⟩
  · simpa [divides] using prod_divides word nd prime m
  · have h := prod_divides (mark::word) (List.nodup_cons.mpr ⟨separate,nd⟩)
      (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ marked) (prime p)) m
    simpa only [List.map_cons, List.prod_cons] using h

/-- Exact finite-lattice expansion, with all coefficients still on
the original selected words. The result holds for any terminal score
assignment, and keeps the level rule visible on both sides. -/
theorem counted_eq (width A mark : ℕ) (terminal charge : ℕ → ℤ) (level : ℤ)
    (checked : Bool) (ps : List ℕ) (nd : ps.Nodup) (prime : ∀ p ∈ ps, p.Prime)
    (markSpec : mark=1 ∨ mark.Prime ∧ mark ∉ ps) :
    (∑ m ∈ (Ioo A (A+2*halfRadius width)).filter Odd, halfTent width A m *
        (divides m mark * hard terminal charge (divides m) level checked ps)) =
      (halfRadius width : ℝ)/(2*mark:ℕ) *
        hard terminal charge reciprocal level checked ps +
      remainder width A mark terminal charge level checked ps := by
  let I := Ioo A (A+2*halfRadius width)
  let U := terms ps
  let K := sign terminal charge level checked
  have coef (m : ℕ) : divides m mark * hard terminal charge (divides m) level checked ps =
      ∑ word ∈ U, K word * divides m (mark*word.prod) := by
    unfold hard
    rw [total_eq _ _ _ _ _ nd, mul_sum]
    apply sum_congr rfl
    intro word hw
    have sub := List.mem_sublists'.mp (List.mem_toFinset.mp hw)
    have separate : mark=1 ∨ mark.Prime ∧ mark ∉ word :=
      markSpec.imp id (fun h => ⟨h.1, fun hm => h.2 (sub.subset hm)⟩)
    rw [factor]
    change (divides m mark) * (K word * (word.map (divides m)).prod) = _
    rw [mul_left_comm, mark_indicator (nd.sublist sub) (fun p hp => prime p (sub.subset hp)) separate]
  simp_rw [coef, mul_sum]
  rw [sum_comm]
  have exactMass (word : List ℕ) :
      (∑ m ∈ I.filter Odd, halfTent width A m * (K word * divides m (mark*word.prod))) =
        K word * (ScoreSieveOddTent.discrepancy width A (mark*word.prod) +
          (halfRadius width:ℝ)/(2*mark:ℕ)*(word.prod:ℝ)⁻¹) := by
    unfold ScoreSieveOddTent.discrepancy
    have base : (halfRadius width:ℝ)/(2*(mark*word.prod):ℕ) =
        (halfRadius width:ℝ)/(2*mark:ℕ)*(word.prod:ℝ)⁻¹ := by
      simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
      ring
    rw [base, sub_add_cancel, mul_sum]
    simp only [I, sum_filter]
    apply sum_congr rfl
    intro m _
    unfold divides
    by_cases o : Odd m <;> by_cases d : mark*word.prod ∣ m <;> simp [o,d,mul_comm]
  rw [sum_congr rfl (fun w _ => exactMass w)]
  unfold hard remainder
  rw [total_eq _ _ _ _ _ nd]
  simp only [mul_add, sum_add_distrib, mul_sum]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro w _
  rw [factor, reciprocal_prod]
  dsimp only [K, sign]
  ring

#print axioms counted_eq

end
end OppermannP2.ScoreSieveHardExpansion
