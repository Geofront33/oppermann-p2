import OppermannP2.Analytic.WeightedPrimeAxisBudget
import OppermannP2.Analytic.WeightedMarkedRectangle

/-! Combine the sharper Selberg lag factors with the weighted prime-axis D7 rectangle. -/

namespace OppermannP2.WeightedMarkedRectangle

open Finset Real BrunBudget BrunLag BrunRectangle WeightedAxisNorms WeightedBrunLags
open LegendreP2.DyadicPrimeMass (Theta4)
open private prime_norm_words modulus_norm_words word_nonneg
  from OppermannP2.Analytic.WeightedMarkedRectangle
open private forward_subset_closed from OppermannP2.Analytic.BrunRectangle

private theorem alpha_nonnegative (d : ℕ) : 0 ≤ alpha d := by
  unfold alpha
  split
  · exact le_min (by positivity) (by positivity)
  · positivity

private theorem positive_nonnegative (b : ℕ) : 0 ≤ positiveFactor b := by
  dsimp only [positiveFactor]
  split
  · norm_num
  · exact add_nonneg (mul_nonneg (by norm_num) (alpha_nonnegative _)) (by positivity)

private theorem negative_nonnegative (b : ℕ) : 0 ≤ negativeFactor b := by
  dsimp only [negativeFactor]
  split
  · norm_num
  · exact add_nonneg (mul_nonneg (by norm_num) (alpha_nonnegative _)) (by positivity)

private def factorWord (x : ℚ) : ℕ := fractionWord x.num.toNat x.den

private theorem factorWord_sound {x : ℚ} (nonnegative : 0 ≤ x) :
    (x:ℝ) ≤ value (factorWord x) := by
  have numNonnegative := Rat.num_nonneg.mpr nonnegative
  have numerator : (x.num.toNat:ℝ) = (x.num:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg numNonnegative
  rw [Rat.cast_def,←numerator]
  exact fractionWord_sound _ _ x.den_pos

def selbergPositiveWord (j : ℕ) : ℕ := factorWord (positiveFactor j)

def selbergNegativeWord (j : ℕ) : ℕ := factorWord (negativeFactor j)

private theorem prime_axis_lags {B : Finset ℕ} {i j u : ℕ}
    (hi : 2 ≤ i) (hj : 1 ≤ j) (hji : j ≤ i) (box : B ⊆ Ico (2^i) (2*2^i))
    (prime : ∀ q∈B, q.Prime) (hu : u∈B) :
    u ≠ 2 ∧ LargePrimeLags u (2^j) (forwardLags B (2^j) u) ∧
      LargePrimeLags u (2^j) (backwardLags B (2^j) u) := by
  have large {q : ℕ} (hq : q∈B) : 2^j < q :=
    prime_above_shift_of_dyadic_box hi hji (prime q hq) (mem_Ico.mp (box hq)).1
  have two : 2 ≤ (2:ℕ)^j := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hj
  exact ⟨ne_of_gt (two.trans_lt (large hu)),
    Or.inl (fun d hd =>
      let neighbour := (mem_filter.mp hd).2
      ⟨prime (u+d) neighbour,large neighbour⟩),
    Or.inr ⟨large hu,fun d hd =>
      let neighbour := (mem_filter.mp hd).2.2
      ⟨prime (u-d) neighbour,large neighbour⟩⟩⟩

theorem d7_prime_selberg_with_modes (tight separate : Bool) (theta : Theta4) {n A a i r j rho : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (hi : 47 ≤ i) (hj : 1 ≤ j) (hji : j ≤ i) (hmax : j ≤ 4096) (P D : Finset ℕ) (w c : ℕ → ℝ)
    (primeBox : P ⊆ Ico (2^i) (2*2^i)) (modBox : D ⊆ Ico (2^r) (2*2^r))
    (prime : ∀ p ∈ P, p.Prime) (squarefree : ∀ d ∈ D, Squarefree d)
    (hw : ∀ p ∈ P, |w p| ≤ 1) (hc : ∀ d ∈ D, |c d| ≤ 1)
    (count : (D.card:ℝ) ≤ value rho*((2^r:ℕ):ℝ))
    {powers : Powers} (checked : ValidPowers i r j a powers) :
    |halfTentRectangle n A D P c w|/sqrt ((n:ℝ)^2+2*n) ≤
      value (WeightedBrunBudget.modeWord separate powers (selbergPositiveWord j) (selbergNegativeWord j)
        (d7PrimeWord (tight || separate) i) (modulusWord r rho)) := by
  obtain ⟨plo,phi⟩ := d7_mode_prime_norm_words tight separate theta hi primeBox prime hw
  obtain ⟨dlo,dhi⟩ := modulus_norm_words modBox squarefree hc count
  have backwardSubset (u : ℕ) : backwardLags P (2^j) u ⊆ Icc 1 (2^j) := fun _ hd =>
    let h := mem_Ico.mp (mem_filter.mp hd).1
    mem_Icc.mpr ⟨h.1,h.2.le⟩
  let axes {u : ℕ} (hu : u∈P) := prime_axis_lags (by omega : 2 ≤ i) hj hji primeBox prime hu
  have positive : 0 ≤ (positiveFactor j:ℝ) := by exact_mod_cast positive_nonnegative j
  have negative : 0 ≤ (negativeFactor j:ℝ) := by exact_mod_cast negative_nonnegative j
  apply WeightedBrunBudget.mode_word_sound separate hn hA hji score D P c w modBox primeBox
    (ρ := 0.59 * value (d7PrimeWord (tight || separate) i)) (τ := value (modulusWord r rho))
    (ρLow := d7LowFactor separate*(0.59 * value (d7PrimeWord (tight || separate) i))) (τLow := value (modulusWord r rho))
    (mul_nonneg (by norm_num) (word_nonneg _)) (word_nonneg _) positive negative
    (mul_nonneg (d7LowFactor_nonnegative _) (mul_nonneg (by norm_num) (word_nonneg _))) (word_nonneg _)
    (by intro h; subst separate; simp [d7LowFactor])
    (by intro h; subst separate; simp only [d7LowFactor,ite_true]; exact le_of_eq (by ring))
    dlo dhi plo phi
    (fun u hu => positive_dyadic_prime_lags_le hj hmax (prime u hu) (axes hu).1
      forward_subset_closed (axes hu).2.1)
    (fun u hu => positive_dyadic_prime_lags_le hj hmax (prime u hu) (axes hu).1
      (backwardSubset u) (axes hu).2.2)
    (fun u hu => negative_dyadic_prime_lags_le hj hmax (prime u hu) (axes hu).1
      forward_subset_closed (axes hu).2.1)
    (fun u hu => negative_dyadic_prime_lags_le hj hmax (prime u hu) (axes hu).1
      (backwardSubset u) (axes hu).2.2)
    checked (factorWord_sound (positive_nonnegative j)) (factorWord_sound (negative_nonnegative j))
  exact Eq.le (by ring)

theorem d7_prime_selberg_with_norm (tight : Bool) (theta : Theta4) {n A a i r j rho : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (hi : 47 ≤ i) (hj : 1 ≤ j) (hji : j ≤ i) (hmax : j ≤ 4096) (P D : Finset ℕ) (w c : ℕ → ℝ)
    (primeBox : P ⊆ Ico (2^i) (2*2^i)) (modBox : D ⊆ Ico (2^r) (2*2^r))
    (prime : ∀ p ∈ P, p.Prime) (squarefree : ∀ d ∈ D, Squarefree d)
    (hw : ∀ p ∈ P, |w p| ≤ 1) (hc : ∀ d ∈ D, |c d| ≤ 1)
    (count : (D.card:ℝ) ≤ value rho*((2^r:ℕ):ℝ))
    {powers : Powers} (checked : ValidPowers i r j a powers) :
    |halfTentRectangle n A D P c w|/sqrt ((n:ℝ)^2+2*n) ≤
      value (WeightedBrunBudget.word powers (selbergPositiveWord j) (selbergNegativeWord j)
        (d7PrimeWord tight i) (modulusWord r rho)) := by
  simpa only [Bool.or_false,WeightedBrunBudget.modeWord,Bool.false_eq_true,ite_false] using
    d7_prime_selberg_with_modes tight false theta hn hA score hi hj hji hmax P D w c primeBox modBox prime squarefree hw hc count checked

theorem d7_prime_selberg (theta : Theta4) {n A a i r j rho : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (hi : 47 ≤ i) (hj : 1 ≤ j) (hji : j ≤ i) (hmax : j ≤ 4096) (P D : Finset ℕ) (w c : ℕ → ℝ)
    (primeBox : P ⊆ Ico (2^i) (2*2^i)) (modBox : D ⊆ Ico (2^r) (2*2^r))
    (prime : ∀ p ∈ P, p.Prime) (squarefree : ∀ d ∈ D, Squarefree d)
    (hw : ∀ p ∈ P, |w p| ≤ 1) (hc : ∀ d ∈ D, |c d| ≤ 1)
    (count : (D.card:ℝ) ≤ value rho*((2^r:ℕ):ℝ))
    {powers : Powers} (checked : ValidPowers i r j a powers) :
    |halfTentRectangle n A D P c w|/sqrt ((n:ℝ)^2+2*n) ≤
      value (WeightedBrunBudget.word powers (selbergPositiveWord j) (selbergNegativeWord j)
        (primeWord i) (modulusWord r rho)) :=
  d7_prime_selberg_with_norm false theta hn hA score hi hj hji hmax P D w c primeBox modBox prime squarefree hw hc count checked

#print axioms d7_prime_selberg
#print axioms d7_prime_selberg_with_norm
#print axioms d7_prime_selberg_with_modes

end OppermannP2.WeightedMarkedRectangle
