import OppermannP2.Analytic.BrunSquarefreeLags
import OppermannP2.Analytic.WeightedBrunSelbergRectangle

/-! Use one interval-density estimate in both modulus lag directions. -/

namespace OppermannP2.WeightedMarkedRectangle

open Finset Real BrunBudget BrunLag BrunRectangle WeightedAxisNorms WeightedBrunLags
open LegendreP2.DyadicPrimeMass (Theta4)
open private prime_norm_words modulus_norm_words swap word_nonneg
  from OppermannP2.Analytic.WeightedMarkedRectangle
open private factorWord factorWord_sound from OppermannP2.Analytic.WeightedBrunSelbergRectangle
open private forward_subset_closed from OppermannP2.Analytic.BrunRectangle
open private pow_half_le_sqrt_pow from OppermannP2.Analytic.BrunLagDyadic

private def positiveFactorSquarefree (j : ℕ) : ℚ :=
  min (4/15) ((622/1000)*(4/15)+32*(385/1000)/2^j)

private def negativeFactorSquarefree (j : ℕ) : ℚ :=
  min (4/3) ((622/1000)*(4/3)+32/2^(j/2))

private theorem positiveFactorSquarefree_nonnegative (j : ℕ) : 0 ≤ positiveFactorSquarefree j :=
  le_min (by norm_num) (by positivity)

private theorem negativeFactorSquarefree_nonnegative (j : ℕ) : 0 ≤ negativeFactorSquarefree j :=
  le_min (by norm_num) (by positivity)

def squarefreePositiveWord (j : ℕ) : ℕ := factorWord (positiveFactorSquarefree j)

def squarefreeNegativeWord (j : ℕ) : ℕ := factorWord (negativeFactorSquarefree j)

private theorem price_squarefree_lags {a : Finset ℕ} {j : ℕ}
    (lags : a ⊆ Icc 1 (2^j))
    (count : ∀ i k, 1 ≤ i → i ≤ k → k ≤ 2^j →
      ((a ∩ Icc i k).card:ℝ) ≤ 0.622*((Icc i k).card:ℝ)+32)
    (originalPositive : (∑ k∈a,positiveWeight ((2^j:ℕ):ℝ) k) ≤ (4/15:ℝ)*((2^j:ℕ):ℝ))
    (originalNegative : (∑ k∈a,negativeWeight ((2^j:ℕ):ℝ) k) ≤ (4/3:ℝ)*sqrt ((2^j:ℕ):ℝ)) :
    (∑ k∈a,positiveWeight ((2^j:ℕ):ℝ) k) ≤ (positiveFactorSquarefree j:ℝ)*((2^j:ℕ):ℝ) ∧
    (∑ k∈a,negativeWeight ((2^j:ℕ):ℝ) k) ≤ (negativeFactorSquarefree j:ℝ)*sqrt ((2^j:ℕ):ℝ) := by
  obtain ⟨positive,negative⟩ := squarefree_weighted_lags (by positivity) lags count
  constructor
  · unfold positiveFactorSquarefree
    push_cast at positive originalPositive ⊢
    rw [min_mul_of_nonneg _ _ (by positivity)]
    refine le_min originalPositive (positive.trans_eq ?_)
    field_simp
    ring
  · unfold negativeFactorSquarefree
    push_cast at negative originalNegative ⊢
    rw [min_mul_of_nonneg _ _ (sqrt_nonneg _)]
    refine le_min originalNegative (negative.trans ?_)
    have extra : (32:ℝ) ≤ 32/(2:ℝ)^(j/2)*sqrt ((2:ℝ)^j) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_half_le_sqrt_pow j) (by norm_num)
    have expanded :
        ((622/1000:ℝ)*(4/3)+32/(2:ℝ)^(j/2))*sqrt ((2:ℝ)^j) =
        0.622*((4/3)*sqrt ((2:ℝ)^j))+32/(2:ℝ)^(j/2)*sqrt ((2:ℝ)^j) := by ring
    rw [expanded]
    exact add_le_add le_rfl extra

theorem d7_modulus_squarefree_with_modes (tight separate : Bool) (theta : Theta4) {n A a i r j rho : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (hi : 47 ≤ i) (hj : j ≤ r) (P D : Finset ℕ) (w c : ℕ → ℝ)
    (primeBox : P ⊆ Ico (2^i) (2*2^i)) (modBox : D ⊆ Ico (2^r) (2*2^r))
    (prime : ∀ p∈P, p.Prime) (squarefree : ∀ d∈D, Squarefree d)
    (hw : ∀ p∈P, |w p| ≤ 1) (hc : ∀ d∈D, |c d| ≤ 1)
    (count : (D.card:ℝ) ≤ value rho*((2^r:ℕ):ℝ))
    {powers : Powers} (checked : ValidPowers r i j a powers) :
    |halfTentRectangle n A D P c w|/sqrt ((n:ℝ)^2+2*n) ≤
      value (WeightedBrunBudget.modeWord separate powers (squarefreePositiveWord j) (squarefreeNegativeWord j)
        (modulusWord r rho) (d7PrimeWord (tight || separate) i)) := by
  obtain ⟨plo,phi⟩ := d7_mode_prime_norm_words tight separate theta hi primeBox prime hw
  obtain ⟨dlo,dhi⟩ := modulus_norm_words modBox squarefree hc count
  have radius : 0 < (2:ℕ)^j := by positivity
  let front (u : ℕ) :=
    let old := ordinary_lag_budgets (B:=D) (u:=u) radius
    price_squarefree_lags forward_subset_closed
      (fun _ _ _ ordered _ => forward_squarefree_count squarefree ordered) old.1 old.2
  have behind (u : ℕ) (member : u∈D) :=
    let old := ordinary_backward (B:=D) (u:=u) radius
    have maxLag : 2^j ≤ u := (Nat.pow_le_pow_right (by decide) hj).trans (mem_Ico.mp (modBox member)).1
    have sub : backwardLags D (2^j) u ⊆ Icc 1 (2^j) := fun _ hk =>
      let h := mem_Ico.mp (mem_filter.mp hk).1
      mem_Icc.mpr ⟨h.1,h.2.le⟩
    price_squarefree_lags sub
      (fun _ _ _ ordered last => backward_squarefree_count squarefree ordered (last.trans maxLag)) old.1 old.2
  rw [swap n A D P c w]
  apply WeightedBrunBudget.mode_word_sound separate hn hA hj score P D w c primeBox modBox
    (ρ := value (modulusWord r rho)) (τ := 0.59 * value (d7PrimeWord (tight || separate) i))
    (ρLow := value (modulusWord r rho)) (τLow := d7LowFactor separate*(0.59 * value (d7PrimeWord (tight || separate) i)))
    (word_nonneg _) (mul_nonneg (by norm_num) (word_nonneg _))
    (by exact_mod_cast positiveFactorSquarefree_nonnegative j)
    (by exact_mod_cast negativeFactorSquarefree_nonnegative j)
    (word_nonneg _) (mul_nonneg (d7LowFactor_nonnegative _) (mul_nonneg (by norm_num) (word_nonneg _)))
    (by intro h; subst separate; simp [d7LowFactor])
    (by intro h; subst separate; simp only [d7LowFactor,ite_true]; exact le_of_eq (by ring))
    plo phi dlo dhi (fun u _ => (front u).1) (fun u h => (behind u h).1)
    (fun u _ => (front u).2) (fun u h => (behind u h).2)
    checked (factorWord_sound (positiveFactorSquarefree_nonnegative j))
    (factorWord_sound (negativeFactorSquarefree_nonnegative j))
  exact Eq.le (by ring)

theorem d7_modulus_squarefree_with_norm (tight : Bool) (theta : Theta4) {n A a i r j rho : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (hi : 47 ≤ i) (hj : j ≤ r) (P D : Finset ℕ) (w c : ℕ → ℝ)
    (primeBox : P ⊆ Ico (2^i) (2*2^i)) (modBox : D ⊆ Ico (2^r) (2*2^r))
    (prime : ∀ p∈P, p.Prime) (squarefree : ∀ d∈D, Squarefree d)
    (hw : ∀ p∈P, |w p| ≤ 1) (hc : ∀ d∈D, |c d| ≤ 1)
    (count : (D.card:ℝ) ≤ value rho*((2^r:ℕ):ℝ))
    {powers : Powers} (checked : ValidPowers r i j a powers) :
    |halfTentRectangle n A D P c w|/sqrt ((n:ℝ)^2+2*n) ≤
      value (WeightedBrunBudget.word powers (squarefreePositiveWord j) (squarefreeNegativeWord j)
        (modulusWord r rho) (d7PrimeWord tight i)) := by
  simpa only [Bool.or_false,WeightedBrunBudget.modeWord,Bool.false_eq_true,ite_false] using
    d7_modulus_squarefree_with_modes tight false theta hn hA score hi hj P D w c primeBox modBox prime squarefree hw hc count checked

theorem d7_modulus_squarefree (theta : Theta4) {n A a i r j rho : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (hi : 47 ≤ i) (hj : j ≤ r) (P D : Finset ℕ) (w c : ℕ → ℝ)
    (primeBox : P ⊆ Ico (2^i) (2*2^i)) (modBox : D ⊆ Ico (2^r) (2*2^r))
    (prime : ∀ p∈P, p.Prime) (squarefree : ∀ d∈D, Squarefree d)
    (hw : ∀ p∈P, |w p| ≤ 1) (hc : ∀ d∈D, |c d| ≤ 1)
    (count : (D.card:ℝ) ≤ value rho*((2^r:ℕ):ℝ))
    {powers : Powers} (checked : ValidPowers r i j a powers) :
    |halfTentRectangle n A D P c w|/sqrt ((n:ℝ)^2+2*n) ≤
      value (WeightedBrunBudget.word powers (squarefreePositiveWord j) (squarefreeNegativeWord j)
        (modulusWord r rho) (primeWord i)) :=
  d7_modulus_squarefree_with_norm false theta hn hA score hi hj P D w c primeBox modBox prime squarefree hw hc count checked

#print axioms d7_modulus_squarefree
#print axioms d7_modulus_squarefree_with_norm
#print axioms d7_modulus_squarefree_with_modes

end OppermannP2.WeightedMarkedRectangle
