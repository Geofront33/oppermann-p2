import OppermannP2.Analytic.D9CoarseWeightedHeightBudget

/-! Height transfer with the weighted norms on both possible differencing axes. -/

namespace OppermannP2.WeightedMarkedRectangle

open Finset Real BrunBudget BrunLag BrunRectangle WeightedAxisNorms WeightedBrunLags
open LegendreP2.DyadicPrimeMass (Theta4)
open private prime_norm_words modulus_norm_words swap word_nonneg prime_count_word
  from OppermannP2.Analytic.WeightedMarkedRectangle

theorem d7_modulus_height (theta : Theta4) {n A a₀ a i r j rho : ℕ} (hn : 1999 ≤ n) (ordered : a₀≤a)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (hi : 47 ≤ i) (hj : j ≤ r) (P D : Finset ℕ) (w c : ℕ → ℝ)
    (primeBox : P ⊆ Ico (2^i) (2*2^i)) (modBox : D ⊆ Ico (2^r) (2*2^r))
    (prime : ∀ p ∈ P, p.Prime) (squarefree : ∀ d ∈ D,Squarefree d)
    (hw : ∀ p ∈ P, |w p| ≤ 1) (hc : ∀ d ∈ D, |c d| ≤ 1)
    (count : (D.card:ℝ) ≤ value rho*((2^r:ℕ):ℝ))
    {powers : Powers} (checked : ValidPowers r i j a₀ powers) :
    |halfTentRectangle n A D P c w|/sqrt ((n:ℝ)^2+2*n) ≤
      heightDecay a₀ a*value (WeightedBrunBudget.word powers ordinaryPositiveWord ordinaryNegativeWord
        (modulusWord r rho) (primeWord i)) := by
  obtain ⟨plo,phi⟩ := prime_norm_words theta hi primeBox prime hw
  obtain ⟨dlo,dhi⟩ := modulus_norm_words modBox squarefree hc count
  have posR : 0 < (2:ℕ)^j := by positivity
  rw [swap n A D P c w]
  apply WeightedBrunBudget.word_sound_height hn ordered hA hj score P D w c primeBox modBox
    (ρ := value (modulusWord r rho)) (τ := 0.59 * value (primeWord i))
    (α := 4/15) (β := 4/3)
    (word_nonneg _) (mul_nonneg (by norm_num) (word_nonneg _)) (by norm_num) (by norm_num)
    plo phi dlo dhi
    (fun _ _ => (BrunRectangle.ordinary_lag_budgets posR).1)
    (fun _ _ => (ordinary_backward posR).1)
    (fun _ _ => (BrunRectangle.ordinary_lag_budgets posR).2)
    (fun _ _ => (ordinary_backward posR).2)
    checked ordinary_lag_words.1 ordinary_lag_words.2
  exact Eq.le (by ring)

theorem d7_prime_height (theta : Theta4) {n A a₀ a i r j rho lag : ℕ} (hn : 1999 ≤ n) (ordered : a₀≤a)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (hi : 47 ≤ i) (hj : 1 ≤ j) (hji : j ≤ i) (hmax : j ≤ 4096) (P D : Finset ℕ) (w c : ℕ → ℝ)
    (primeBox : P ⊆ Ico (2^i) (2*2^i)) (modBox : D ⊆ Ico (2^r) (2*2^r))
    (prime : ∀ p ∈ P, p.Prime) (squarefree : ∀ d ∈ D,Squarefree d)
    (hw : ∀ p ∈ P, |w p| ≤ 1) (hc : ∀ d ∈ D, |c d| ≤ 1)
    (count : (D.card:ℝ) ≤ value rho*((2^r:ℕ):ℝ))
    {powers : Powers} (checked : ValidPowers i r j a₀ powers) (lagCheck : PowerWord (-(j:ℤ)) 8 lag) :
    |halfTentRectangle n A D P c w|/sqrt ((n:ℝ)^2+2*n) ≤
      heightDecay a₀ a*value (WeightedBrunBudget.word powers (primePositiveWord j) (primeNegativeWord j lag)
        (primeWord i) (modulusWord r rho)) := by
  obtain ⟨plo,phi⟩ := prime_norm_words theta hi primeBox prime hw
  obtain ⟨dlo,dhi⟩ := modulus_norm_words modBox squarefree hc count
  let f {u : ℕ} (hu : u ∈ P) := BrunRectangle.prime_lag_budgets (by omega : 2 ≤ i) hj hji hmax primeBox prime hu
  let b {u : ℕ} (hu : u ∈ P) := prime_backward (by omega : 2 ≤ i) hj hji hmax primeBox prime hu
  have αnn : (0:ℝ) ≤ (originalPositive j:ℝ) := by
    unfold originalPositive
    push_cast
    exact le_min (by norm_num) (mul_nonneg (by norm_num) (le_min (by norm_num) (by positivity)))
  have βnn : (0:ℝ) ≤ min (4/3) ((2:ℝ)^(-(j:ℝ)/8) + 1600/(207*(j:ℝ))) :=
    le_min (by norm_num) (by positivity)
  apply WeightedBrunBudget.word_sound_height hn ordered hA hji score D P c w modBox primeBox
    (ρ := 0.59 * value (primeWord i)) (τ := value (modulusWord r rho))
    (mul_nonneg (by norm_num) (word_nonneg _)) (word_nonneg _) αnn βnn
    dlo dhi plo phi (fun _ hu => (f hu).1) (fun _ hu => (b hu).1)
    (fun _ hu => (f hu).2) (fun _ hu => (b hu).2)
    checked (primePositiveWord_sound hj) (primeNegativeWord_sound hj lagCheck)
  exact Eq.le (by ring)

theorem d6_modulus_height (theta : Theta4) {n A a₀ a i r rho : ℕ} (hn : 1999 ≤ n) (ordered : a₀≤a)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (hi : 47 ≤ i) (P D : Finset ℕ) (w c : ℕ → ℝ)
    (primeBox : P ⊆ Ico (2^i) (2*2^i)) (modBox : D ⊆ Ico (2^r) (2*2^r))
    (prime : ∀ p ∈ P,p.Prime) (squarefree : ∀ d ∈ D,Squarefree d)
    (hw : ∀ p ∈ P,|w p| ≤ 1) (hc : ∀ d ∈ D,|c d| ≤ 1)
    (count : (D.card:ℝ) ≤ value rho*((2^r:ℕ):ℝ))
    {powers : Powers} (checked : ValidPowers r i r a₀ powers) :
    |halfTentRectangle n A D P c w|/sqrt ((n:ℝ)^2+2*n) ≤
      heightDecay a₀ a*value (WeightedD6Budget.word powers rho (primeWord i) (modulusWord r rho)) := by
  obtain ⟨plo,phi⟩ := prime_norm_words theta hi primeBox prime hw
  obtain ⟨dlo,dhi⟩ := modulus_norm_words modBox squarefree hc count
  rw [swap n A D P c w]
  apply WeightedD6Budget.word_sound_height hn ordered hA score P D w c primeBox modBox
    (τ := 0.59 * value (primeWord i)) (η := value (modulusWord r rho))
    (mul_nonneg (by norm_num) (word_nonneg _)) (word_nonneg _)
    plo phi dlo dhi count _ checked
  exact Eq.le (by ring)

theorem d6_prime_height (theta : Theta4) {n A a₀ a i r rho : ℕ} (hn : 1999 ≤ n) (ordered : a₀≤a)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (hi : 47 ≤ i) (P D : Finset ℕ) (w c : ℕ → ℝ)
    (primeBox : P ⊆ Ico (2^i) (2*2^i)) (modBox : D ⊆ Ico (2^r) (2*2^r))
    (prime : ∀ p ∈ P,p.Prime) (squarefree : ∀ d ∈ D,Squarefree d)
    (hw : ∀ p ∈ P,|w p| ≤ 1) (hc : ∀ d ∈ D,|c d| ≤ 1)
    (count : (D.card:ℝ) ≤ value rho*((2^r:ℕ):ℝ))
    {powers : Powers} (checked : ValidPowers i r i a₀ powers) :
    |halfTentRectangle n A D P c w|/sqrt ((n:ℝ)^2+2*n) ≤
      heightDecay a₀ a*value (WeightedD6Budget.word powers (primeWord i) (modulusWord r rho) (primeWord i)) := by
  obtain ⟨plo,phi⟩ := prime_norm_words theta hi primeBox prime hw
  obtain ⟨dlo,dhi⟩ := modulus_norm_words modBox squarefree hc count
  apply WeightedD6Budget.word_sound_height hn ordered hA score D P c w modBox primeBox
    (τ := value (modulusWord r rho)) (η := 0.59 * value (primeWord i))
    (word_nonneg _) (mul_nonneg (by norm_num) (word_nonneg _))
    dlo dhi plo phi (prime_count_word theta hi primeBox prime) _ checked
  exact Eq.le (by ring)

end OppermannP2.WeightedMarkedRectangle
