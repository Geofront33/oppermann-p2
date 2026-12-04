import OppermannP2.Analytic.WeightedBrunBudget
import OppermannP2.Analytic.WeightedD6Budget

/-! Weighted D7 prices with the actual squarefree modulus bin and the
marked binary prime bin. -/

namespace OppermannP2.WeightedMarkedRectangle

open Finset Real BrunBudget BrunLag WeightedAxisNorms WeightedBrunLags
open LegendreP2.DyadicPrimeMass (Theta4)

noncomputable section

def primeWord (i : ℕ) : ℕ := fractionWord 1001 (690*i)

def modulusWord (r rho : ℕ) : ℕ :=
  if 15 ≤ r then min rho (fractionWord 365 1000) else rho

private theorem word_nonneg (a : ℕ) : 0 ≤ value a := by unfold value; positivity

private theorem value_min (a b : ℕ) : value (min a b) = min (value a) (value b) := by
  unfold value
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))]

private theorem squared_coefficient_le {D : Finset ℕ} {f w : ℕ → ℝ}
    (nn : ∀ d ∈ D, 0 ≤ f d) (unit : ∀ d ∈ D, |w d| ≤ 1) :
    (∑ d ∈ D, f d * (w d)^2) ≤ ∑ d ∈ D, f d := by
  apply sum_le_sum
  intro d hd
  have wUp := pow_le_pow_left₀ (abs_nonneg _) (unit d hd) 2
  rw [sq_abs,one_pow] at wUp
  exact (mul_le_mul_of_nonneg_left wUp (nn d hd)).trans_eq (mul_one _)

private theorem prime_norm_words (theta : Theta4) {i : ℕ} (hi : 47 ≤ i) {P : Finset ℕ}
    (box : P ⊆ Ico (2^i) (2*2^i)) (pr : ∀ p ∈ P,p.Prime)
    {w : ℕ → ℝ} (unit : ∀ p ∈ P, |w p| ≤ 1) :
    let L := ((2^i:ℕ):ℝ)
    let bound := 0.59 * value (primeWord i) * L
    (∑ p ∈ P, lowSq L p * (w p)^2) ≤ bound ∧
      (∑ p ∈ P, highSq L p * (w p)^2) ≤ bound := by
  intro L bound
  obtain ⟨lo,up,_⟩ := prime_norms theta hi box pr
  have den : 0 < 690*i := by omega
  have rho : 1.001/(0.69*(i:ℝ)) ≤ value (primeWord i) := by
    have eq : 1.001/(0.69*(i:ℝ)) = (1001:ℝ)/((690*i:ℕ):ℝ) := by
      push_cast
      ring
    rw [eq]
    exact fractionWord_sound 1001 (690*i) den
  have total : 0.59 * (1.001/(0.69*(i:ℝ))) * L ≤ bound := by
    dsimp only [bound]
    gcongr
  exact ⟨(squared_coefficient_le (fun _ _ => sq_nonneg _) unit).trans (lo.trans total),
    (squared_coefficient_le (fun _ _ => sq_nonneg _) unit).trans (up.trans total)⟩

private theorem modulus_norm_words {r rho : ℕ} {D : Finset ℕ}
    (box : D ⊆ Ico (2^r) (2*2^r)) (sq : ∀ d ∈ D,Squarefree d)
    {w : ℕ → ℝ} (unit : ∀ d ∈ D, |w d| ≤ 1)
    (pop : (D.card:ℝ) ≤ value rho * ((2^r:ℕ):ℝ)) :
    let L := ((2^r:ℕ):ℝ)
    let bound := value (modulusWord r rho) * L
    (∑ d ∈ D, lowSq L d * (w d)^2) ≤ bound ∧
      (∑ d ∈ D, highSq L d * (w d)^2) ≤ bound := by
  intro L bound
  have Lp : 0 < L := by dsimp [L]; positivity
  have boxBounds (d : ℕ) (hd : d∈D) : L ≤ d ∧ (d:ℝ) ≤ 2*L := by
    dsimp [L]
    obtain ⟨lo,hi⟩ := mem_Ico.mp (box hd)
    exact ⟨by exact_mod_cast lo, by exact_mod_cast hi.le⟩
  have subLo : (∑ d ∈ D, lowSq L d) ≤ D.card := by
    trans ∑ _d ∈ D, (1:ℝ)
    · apply sum_le_sum
      intro d hd
      have dp := Lp.trans_le (boxBounds d hd).1
      exact (pow_le_pow_left₀ (by positivity : 0 ≤ L/d)
        ((div_le_one dp).mpr (boxBounds d hd).1) 2).trans_eq (by norm_num)
    · simp
  have subHi : (∑ d ∈ D, highSq L d) ≤ D.card := by
    trans ∑ _d ∈ D, (1:ℝ)
    · apply sum_le_sum
      intro d hd
      exact (pow_le_pow_left₀ (by positivity : 0 ≤ (d:ℝ)/(2*L))
        ((div_le_one (by positivity)).mpr (boxBounds d hd).2) 2).trans_eq (by norm_num)
    · simp
  have popLo := subLo.trans pop
  have popHi := subHi.trans pop
  have both : (∑ d ∈ D, lowSq L d) ≤ bound ∧ (∑ d ∈ D, highSq L d) ≤ bound := by
    unfold bound modulusWord
    split_ifs with h
    · rw [value_min]
      have min_scale (x y : ℝ) : min x y * L = min (x*L) (y*L) := by
        rcases le_total x y with hxy | hyx
        · rw [min_eq_left hxy,min_eq_left (mul_le_mul_of_nonneg_right hxy Lp.le)]
        · rw [min_eq_right hyx,min_eq_right (mul_le_mul_of_nonneg_right hyx Lp.le)]
      rw [min_scale]
      obtain ⟨lo,hi⟩ := squarefree_norms
        ((by decide : 32768 ≤ 2^15).trans (Nat.pow_le_pow_right (by decide) h)) box sq
      have scale : (0.365:ℝ) ≤ value (fractionWord 365 1000) := by
        rw [show (0.365:ℝ) = 365/1000 by norm_num]
        simpa only [Nat.cast_ofNat] using fractionWord_sound 365 1000 (by decide)
      exact ⟨le_min popLo (lo.trans (mul_le_mul_of_nonneg_right scale Lp.le)),
        le_min popHi (hi.trans (mul_le_mul_of_nonneg_right scale Lp.le))⟩
    · exact ⟨popLo,popHi⟩
  exact ⟨(squared_coefficient_le (fun _ _ => sq_nonneg _) unit).trans both.1,
    (squared_coefficient_le (fun _ _ => sq_nonneg _) unit).trans both.2⟩

private theorem swap (n A : ℕ) (M B : Finset ℕ) (w c : ℕ → ℝ) :
    halfTentRectangle n A M B w c = halfTentRectangle n A B M c w := by
  unfold halfTentRectangle
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro p _
  rw [mul_comm p d,mul_comm (w p) (c d)]

/-- Weighted short-axis D7 price when the modulus bin is differenced. -/
theorem d7_modulus (theta : Theta4) {n A a i r j rho : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (hi : 47 ≤ i) (hj : j ≤ r) (P D : Finset ℕ) (w c : ℕ → ℝ)
    (primeBox : P ⊆ Ico (2^i) (2*2^i)) (modBox : D ⊆ Ico (2^r) (2*2^r))
    (prime : ∀ p ∈ P, p.Prime) (squarefree : ∀ d ∈ D,Squarefree d)
    (hw : ∀ p ∈ P, |w p| ≤ 1) (hc : ∀ d ∈ D, |c d| ≤ 1)
    (count : (D.card:ℝ) ≤ value rho*((2^r:ℕ):ℝ))
    {powers : Powers} (checked : ValidPowers r i j a powers) :
    |halfTentRectangle n A D P c w|/sqrt ((n:ℝ)^2+2*n) ≤
      value (WeightedBrunBudget.word powers ordinaryPositiveWord ordinaryNegativeWord
        (modulusWord r rho) (primeWord i)) := by
  obtain ⟨plo,phi⟩ := prime_norm_words theta hi primeBox prime hw
  obtain ⟨dlo,dhi⟩ := modulus_norm_words modBox squarefree hc count
  have posR : 0 < (2:ℕ)^j := by positivity
  rw [swap n A D P c w]
  apply WeightedBrunBudget.word_sound hn hA hj score P D w c primeBox modBox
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

/-- Weighted short-axis D7 price when the prime bin is differenced. -/
theorem d7_prime (theta : Theta4) {n A a i r j rho lag : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (hi : 47 ≤ i) (hj : 1 ≤ j) (hji : j ≤ i) (hmax : j ≤ 4096) (P D : Finset ℕ) (w c : ℕ → ℝ)
    (primeBox : P ⊆ Ico (2^i) (2*2^i)) (modBox : D ⊆ Ico (2^r) (2*2^r))
    (prime : ∀ p ∈ P, p.Prime) (squarefree : ∀ d ∈ D,Squarefree d)
    (hw : ∀ p ∈ P, |w p| ≤ 1) (hc : ∀ d ∈ D, |c d| ≤ 1)
    (count : (D.card:ℝ) ≤ value rho*((2^r:ℕ):ℝ))
    {powers : Powers} (checked : ValidPowers i r j a powers) (lagCheck : PowerWord (-(j:ℤ)) 8 lag) :
    |halfTentRectangle n A D P c w|/sqrt ((n:ℝ)^2+2*n) ≤
      value (WeightedBrunBudget.word powers (primePositiveWord j) (primeNegativeWord j lag)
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
  apply WeightedBrunBudget.word_sound hn hA hji score D P c w modBox primeBox
    (ρ := 0.59 * value (primeWord i)) (τ := value (modulusWord r rho))
    (mul_nonneg (by norm_num) (word_nonneg _)) (word_nonneg _) αnn βnn
    dlo dhi plo phi (fun _ hu => (f hu).1) (fun _ hu => (b hu).1)
    (fun _ hu => (f hu).2) (fun _ hu => (b hu).2)
    checked (primePositiveWord_sound hj) (primeNegativeWord_sound hj lagCheck)
  exact Eq.le (by ring)


private theorem prime_count_word (theta : Theta4) {i : ℕ} (hi : 47 ≤ i) {P : Finset ℕ}
    (box : P ⊆ Ico (2^i) (2*2^i)) (pr : ∀ p ∈ P,p.Prime) :
    (P.card:ℝ) ≤ value (primeWord i)*((2^i:ℕ):ℝ) := by
  have subset : P ⊆ ((Ico (2^i) (2*2^i)).filter Nat.Prime) :=
    fun p hp => mem_filter.mpr ⟨box hp,pr p hp⟩
  have rho : 1.001/(0.69*(i:ℝ)) ≤ value (primeWord i) := by
    have eq : 1.001/(0.69*(i:ℝ)) = (1001:ℝ)/((690*i:ℕ):ℝ) := by
      push_cast
      ring
    rw [eq]
    exact fractionWord_sound 1001 (690*i) (by omega)
  have count := dyadic_prime_density theta (by omega : 40 ≤ i)
  have rc := mul_le_mul_of_nonneg_right rho (by positivity : (0:ℝ) ≤ (2:ℝ)^i)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    (Nat.cast_le.mpr (card_le_card subset)).trans (count.trans rc)

/-- Weighted complete D6 price when the modulus bin is differenced. -/
theorem d6_modulus (theta : Theta4) {n A a i r rho : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (hi : 47 ≤ i) (P D : Finset ℕ) (w c : ℕ → ℝ)
    (primeBox : P ⊆ Ico (2^i) (2*2^i)) (modBox : D ⊆ Ico (2^r) (2*2^r))
    (prime : ∀ p ∈ P,p.Prime) (squarefree : ∀ d ∈ D,Squarefree d)
    (hw : ∀ p ∈ P,|w p| ≤ 1) (hc : ∀ d ∈ D,|c d| ≤ 1)
    (count : (D.card:ℝ) ≤ value rho*((2^r:ℕ):ℝ))
    {powers : Powers} (checked : ValidPowers r i r a powers) :
    |halfTentRectangle n A D P c w|/sqrt ((n:ℝ)^2+2*n) ≤
      value (WeightedD6Budget.word powers rho (primeWord i) (modulusWord r rho)) := by
  obtain ⟨plo,phi⟩ := prime_norm_words theta hi primeBox prime hw
  obtain ⟨dlo,dhi⟩ := modulus_norm_words modBox squarefree hc count
  rw [swap n A D P c w]
  apply WeightedD6Budget.word_sound hn hA score P D w c primeBox modBox
    (τ := 0.59 * value (primeWord i)) (η := value (modulusWord r rho))
    (mul_nonneg (by norm_num) (word_nonneg _)) (word_nonneg _)
    plo phi dlo dhi count _ checked
  exact Eq.le (by ring)

/-- Weighted complete D6 price when the prime bin is differenced. -/
theorem d6_prime (theta : Theta4) {n A a i r rho : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (hi : 47 ≤ i) (P D : Finset ℕ) (w c : ℕ → ℝ)
    (primeBox : P ⊆ Ico (2^i) (2*2^i)) (modBox : D ⊆ Ico (2^r) (2*2^r))
    (prime : ∀ p ∈ P,p.Prime) (squarefree : ∀ d ∈ D,Squarefree d)
    (hw : ∀ p ∈ P,|w p| ≤ 1) (hc : ∀ d ∈ D,|c d| ≤ 1)
    (count : (D.card:ℝ) ≤ value rho*((2^r:ℕ):ℝ))
    {powers : Powers} (checked : ValidPowers i r i a powers) :
    |halfTentRectangle n A D P c w|/sqrt ((n:ℝ)^2+2*n) ≤
      value (WeightedD6Budget.word powers (primeWord i) (modulusWord r rho) (primeWord i)) := by
  obtain ⟨plo,phi⟩ := prime_norm_words theta hi primeBox prime hw
  obtain ⟨dlo,dhi⟩ := modulus_norm_words modBox squarefree hc count
  apply WeightedD6Budget.word_sound hn hA score D P c w modBox primeBox
    (τ := value (modulusWord r rho)) (η := 0.59 * value (primeWord i))
    (word_nonneg _) (mul_nonneg (by norm_num) (word_nonneg _))
    dlo dhi plo phi (prime_count_word theta hi primeBox prime) _ checked
  exact Eq.le (by ring)

end
end OppermannP2.WeightedMarkedRectangle
