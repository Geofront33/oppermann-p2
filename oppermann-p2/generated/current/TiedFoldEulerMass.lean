import TiedFoldSupport
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! A finite squarefree divisor family can be priced from its prime
support even when the family depends on the sieve box. -/

namespace OppermannP2.ScoreSieveCoprime

open Finset

theorem squarefree_fold_mass {E S : Finset ℕ} {s P : ℝ}
    (nonidentity : 1 ∉ E) (squarefree : ∀ e ∈ E, Squarefree e)
    (support : ∀ e ∈ E, e.primeFactors ⊆ S)
    (primePrice : (∑ p ∈ S, (p:ℝ)^(-s)) ≤ P) (small : P < 2) :
    (∑ e ∈ E, (e:ℝ)^(-s)) ≤ 2*P/(2-P) := by
  classical
  let E₁ := insert 1 E
  have squarefree₁ {e : ℕ} (he : e ∈ E₁) : Squarefree e := by
    rcases mem_insert.mp he with rfl | h
    · exact squarefree_one
    · exact squarefree e h
  have powers : E₁.image Nat.primeFactors ⊆ S.powerset := by
    intro U hU
    obtain ⟨e,he,rfl⟩ := mem_image.mp hU
    rw [mem_powerset]
    rcases mem_insert.mp he with rfl | h
    · simp
    · exact support e h
  have perInteger {e : ℕ} (he : e ∈ E₁) :
      ∏ p ∈ e.primeFactors, (p:ℝ)^(-s) = (e:ℝ)^(-s) := by
    rw [Real.finsetProd_rpow e.primeFactors (fun p : ℕ => (p:ℝ)) (fun p _ => Nat.cast_nonneg p) (-s), ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree (squarefree₁ he)]
  have sumPaid :
      (∑ e ∈ E, (e:ℝ)^(-s)) + 1 ≤ Real.exp P := calc
    _ = ∑ e ∈ E₁, (e:ℝ)^(-s) := by
      rw [show E₁ = insert 1 E by rfl, sum_insert nonidentity]
      simp [add_comm]
    _ = ∑ U ∈ E₁.image Nat.primeFactors, ∏ p ∈ U, (p:ℝ)^(-s) := by
      rw [sum_image]
      · exact sum_congr rfl fun e he => (perInteger he).symm
      · intro a ha b hb eq
        rw [← Nat.prod_primeFactors_of_squarefree (squarefree₁ ha),
          ← Nat.prod_primeFactors_of_squarefree (squarefree₁ hb), eq]
    _ ≤ ∑ U ∈ S.powerset, ∏ p ∈ U, (p:ℝ)^(-s) :=
      sum_le_sum_of_subset_of_nonneg powers fun _ _ _ => by positivity
    _ = ∏ p ∈ S, (1+(p:ℝ)^(-s)) := (prod_one_add S).symm
    _ ≤ Real.exp (∑ p ∈ S, (p:ℝ)^(-s)) :=
      Real.prod_one_add_le_exp_sum S fun _ => by positivity
    _ ≤ Real.exp P := Real.exp_le_exp.mpr primePrice
  have Pnonneg : 0 ≤ P := (by positivity : 0 ≤ ∑ p ∈ S, (p:ℝ)^(-s)).trans primePrice
  calc
    _ ≤ (2+P)/(2-P)-1 := by linarith only [sumPaid, Real.exp_le_two_add_div_two_sub Pnonneg small]
    _ = _ := by
      field_simp [show (2:ℝ)-P ≠ 0 by linarith]
      ring

theorem tied_fold_mass {E : Finset ℕ} {s P : ℝ}
    (nonidentity : 1 ∉ E) (squarefree : ∀ e ∈ E, Squarefree e)
    (tied : ∀ e ∈ E, tiedEligible e)
    (primePrice : ∀ S : Finset ℕ, (∀ p ∈ S, TiedPrime p) →
      (∑ p ∈ S, (p:ℝ)^(-s)) ≤ P) (small : P < 2) :
    (∑ e ∈ E, (e:ℝ)^(-s)) ≤ 2*P/(2-P) := by
  let S := E.biUnion Nat.primeFactors
  have support : ∀ e ∈ E, e.primeFactors ⊆ S := fun e he p hp =>
    mem_biUnion.mpr ⟨e,he,hp⟩
  have tiedPrime : ∀ p ∈ S, TiedPrime p := by
    intro p hp
    obtain ⟨e,he,hep⟩ := mem_biUnion.mp hp
    exact tied e he p hep
  exact squarefree_fold_mass nonidentity squarefree support (primePrice S tiedPrime) small

#print axioms squarefree_fold_mass
#print axioms tied_fold_mass

end OppermannP2.ScoreSieveCoprime
