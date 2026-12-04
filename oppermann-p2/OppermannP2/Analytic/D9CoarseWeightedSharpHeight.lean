import OppermannP2.Analytic.D9CoarseWeightedSharpGeometry
import OppermannP2.Analytic.D9CoarseWeightedHeight

/-! Transfer a weighted ledger with squarefree and Selberg lag words. -/

namespace OppermannP2.WeightedMarkedRectangle

open Finset Real BrunBudget BrunLag BrunRectangle WeightedAxisNorms WeightedBrunLags
open LegendreP2.DyadicPrimeMass (Theta4)
open private prime_norm_words modulus_norm_words swap word_nonneg from OppermannP2.Analytic.WeightedMarkedRectangle
open private factorWord_sound positive_nonnegative negative_nonnegative prime_axis_lags
  from OppermannP2.Analytic.WeightedBrunSelbergRectangle
open private positiveFactorSquarefree negativeFactorSquarefree positiveFactorSquarefree_nonnegative
  negativeFactorSquarefree_nonnegative price_squarefree_lags from OppermannP2.Analytic.WeightedBrunSquarefreeRectangle
open private forward_subset_closed from OppermannP2.Analytic.BrunRectangle

theorem d7_modulus_squarefree_height (theta : Theta4) {n A a₀ a i r j rho : ℕ} (hn : 1999 ≤ n) (ordered : a₀≤a)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (hi : 47 ≤ i) (hj : j ≤ r) (P D : Finset ℕ) (w c : ℕ → ℝ)
    (primeBox : P ⊆ Ico (2^i) (2*2^i)) (modBox : D ⊆ Ico (2^r) (2*2^r))
    (prime : ∀ p∈P, p.Prime) (squarefree : ∀ d∈D, Squarefree d)
    (hw : ∀ p∈P, |w p| ≤ 1) (hc : ∀ d∈D, |c d| ≤ 1)
    (count : (D.card:ℝ) ≤ value rho*((2^r:ℕ):ℝ))
    {powers : Powers} (checked : ValidPowers r i j a₀ powers) :
    |halfTentRectangle n A D P c w|/sqrt ((n:ℝ)^2+2*n) ≤
      heightDecay a₀ a*value (WeightedBrunBudget.word powers (squarefreePositiveWord j) (squarefreeNegativeWord j)
        (modulusWord r rho) (primeWord i)) := by
  obtain ⟨plo,phi⟩ := prime_norm_words theta hi primeBox prime hw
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
  apply WeightedBrunBudget.word_sound_height hn ordered hA hj score P D w c primeBox modBox
    (ρ := value (modulusWord r rho)) (τ := 0.59 * value (primeWord i))
    (word_nonneg _) (mul_nonneg (by norm_num) (word_nonneg _))
    (by exact_mod_cast positiveFactorSquarefree_nonnegative j)
    (by exact_mod_cast negativeFactorSquarefree_nonnegative j)
    plo phi dlo dhi (fun u _ => (front u).1) (fun u h => (behind u h).1)
    (fun u _ => (front u).2) (fun u h => (behind u h).2)
    checked (factorWord_sound (positiveFactorSquarefree_nonnegative j))
    (factorWord_sound (negativeFactorSquarefree_nonnegative j))
  exact Eq.le (by ring)

theorem d7_prime_selberg_height (theta : Theta4) {n A a₀ a i r j rho : ℕ} (hn : 1999 ≤ n) (ordered : a₀≤a)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (hi : 47 ≤ i) (hj : 1 ≤ j) (hji : j ≤ i) (hmax : j ≤ 4096) (P D : Finset ℕ) (w c : ℕ → ℝ)
    (primeBox : P ⊆ Ico (2^i) (2*2^i)) (modBox : D ⊆ Ico (2^r) (2*2^r))
    (prime : ∀ p ∈ P, p.Prime) (squarefree : ∀ d ∈ D, Squarefree d)
    (hw : ∀ p ∈ P, |w p| ≤ 1) (hc : ∀ d ∈ D, |c d| ≤ 1)
    (count : (D.card:ℝ) ≤ value rho*((2^r:ℕ):ℝ))
    {powers : Powers} (checked : ValidPowers i r j a₀ powers) :
    |halfTentRectangle n A D P c w|/sqrt ((n:ℝ)^2+2*n) ≤
      heightDecay a₀ a*value (WeightedBrunBudget.word powers (selbergPositiveWord j) (selbergNegativeWord j)
        (primeWord i) (modulusWord r rho)) := by
  obtain ⟨plo,phi⟩ := prime_norm_words theta hi primeBox prime hw
  obtain ⟨dlo,dhi⟩ := modulus_norm_words modBox squarefree hc count
  have backwardSubset (u : ℕ) : backwardLags P (2^j) u ⊆ Icc 1 (2^j) := fun _ hd =>
    let h := mem_Ico.mp (mem_filter.mp hd).1
    mem_Icc.mpr ⟨h.1,h.2.le⟩
  let axes {u : ℕ} (hu : u∈P) := prime_axis_lags (by omega : 2 ≤ i) hj hji primeBox prime hu
  have positive : 0 ≤ (positiveFactor j:ℝ) := by exact_mod_cast positive_nonnegative j
  have negative : 0 ≤ (negativeFactor j:ℝ) := by exact_mod_cast negative_nonnegative j
  apply WeightedBrunBudget.word_sound_height hn ordered hA hji score D P c w modBox primeBox
    (ρ := 0.59 * value (primeWord i)) (τ := value (modulusWord r rho))
    (mul_nonneg (by norm_num) (word_nonneg _)) (word_nonneg _) positive negative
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

end OppermannP2.WeightedMarkedRectangle

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget WeightedMarkedRectangle
open D9Terminal (Anchor lastBit markWord moduliInBit normalizationWord primesInBit)
open BrunMarkedAdapter (sieveSign sieveSign_abs_le)
open HalfTable (halfTableVolume)
open HighMarkedRosser (upperModuli weight)
open LegendreP2.DyadicPrimeMass (Theta4)
open private D9Terminal.prime_box D9Terminal.modulus_box D9Terminal.prime_count D9Terminal.prime_mem
  D9Terminal.unitWeight D9Terminal.unitWeight_abs from OppermannP2.Analytic.D9TerminalSpatial
open private D9TerminalFirst.swap from OppermannP2.Analytic.D9TerminalSpatial1837

theorem Method.sharp_weighted_sound_height {n A i r a₀ a : ℕ} (m : Method) (valid : m.valid i r a₀)
    (theta : Theta4) (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (ordered : a₀≤a) (score : (2:ℕ)^a ≤ (n^2+2*n)^4) (hi : 47 ≤ i)
    (P D : Finset ℕ) (w c : ℕ → ℝ)
    (primeBox : P ⊆ Ico (2^i) (2*2^i)) (modulusBox : D ⊆ Ico (2^r) (2*2^r))
    (prime : ∀ p ∈ P, p.Prime) (squarefree : ∀ d ∈ D, Squarefree d)
    (primeWeight : ∀ p ∈ P, |w p| ≤ 1) (modulusWeight : ∀ d ∈ D, |c d| ≤ 1)
    {density : ℕ} (primeCount : (P.card:ℝ) ≤ value (primeWord i)*(2:ℝ)^i)
    (modulusCount : (D.card:ℝ) ≤ value density*(2:ℝ)^r) :
    |halfTentRectangle n A D P c w|/sqrt ((n:ℝ)^2+2*n) ≤
      heightDecay a₀ a*value (m.sharpWeightedWord i r density) := by
  have count : (D.card:ℝ) ≤ value density*((2^r:ℕ):ℝ) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using modulusCount
  cases m with
  | early =>
    have anchorLow : 4*(a₀/4) ≤ a₀ := by omega
    have early := early_modulus_cell_quarter (A:=A) hn (anchorLow.trans ordered) valid score
      D P c w modulusBox primeBox modulusWeight primeWeight
    have decay : heightDecay (4*(a₀/4)) a ≤ heightDecay a₀ a := by
      unfold heightDecay binaryPower
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have cast : ((4*(a₀/4):ℕ):ℝ) ≤ a₀ := Nat.cast_le.mpr anchorLow
      linarith only [cast]
    exact early.trans (mul_le_mul_of_nonneg_right decay (by unfold value; positivity))
  | direct first second =>
    rw [D9TerminalFirst.swap n A]
    exact direct_price_height hn ordered score P D w c primeBox modulusBox
      primeWeight modulusWeight primeCount modulusCount valid.1 valid.2
  | d6 onPrime powers =>
    cases onPrime
    · exact d6_modulus_height theta hn ordered hA score hi P D w c primeBox modulusBox
        prime squarefree primeWeight modulusWeight count valid
    · exact d6_prime_height theta hn ordered hA score hi P D w c primeBox modulusBox
        prime squarefree primeWeight modulusWeight count valid
  | ordinary shift powers =>
    exact d7_modulus_squarefree_height theta hn ordered hA score hi valid.1 P D w c primeBox modulusBox
      prime squarefree primeWeight modulusWeight count valid.2
  | prime shift powers lag =>
    obtain ⟨_, positive, fits, cap, powers, _⟩ := valid
    exact d7_prime_selberg_height theta hn ordered hA score hi positive fits cap P D w c primeBox modulusBox
      prime squarefree primeWeight modulusWeight count powers

theorem sharp_weighted_marked_sound_height {anchor : Anchor} {n A i j a₀ a : ℕ}
    (theta : Theta4) (wide : 160 ≤ anchor.cutoff) (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (ordered : a₀≤a) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (hi : i∈anchor.bits) (index : 47 ≤ i) (validLevel : 9 ≤ j)
    (density : ℕ → ℕ) (methods : ℕ → Method)
    (densities : ∀ r∈Icc 0 (lastBit j), ((moduliInBit anchor j r).card:ℝ) ≤ value (density r)*(2:ℝ)^r)
    (checked : ∀ r∈Icc 0 (lastBit j), (methods r).valid i r a₀) :
    |halfTentRectangle n A (upperModuli anchor.cutoff j) (primesInBit anchor i) sieveSign (weight anchor.mark)| ≤
      heightDecay a₀ a*value (sharpWeightedMarkedWord anchor i j density methods)*halfTableVolume n anchor.cutoff := by
  let g := heightDecay a₀ a
  let sumWord := ∑ r∈Icc 0 (lastBit j), (methods r).sharpWeightedWord i r (density r)
  have primeCount : ((primesInBit anchor i).card:ℝ) ≤ value (primeWord i)*(2:ℝ)^i := by
    simpa only [primeWord, D9TerminalFirst.primeDensityWord, Nat.cast_pow, Nat.cast_ofNat] using
      D9Terminal.prime_count theta wide hi
  have total :
      (∑ r∈Icc 0 (lastBit j), |halfTentRectangle n A (moduliInBit anchor j r)
        (primesInBit anchor i) sieveSign (D9Terminal.unitWeight anchor i)|/sqrt ((n:ℝ)^2+2*n)) ≤
        g*value sumWord := by
    simp only [sumWord,value,Nat.cast_sum,sum_div,mul_sum]
    apply sum_le_sum
    intro r hr
    exact (methods r).sharp_weighted_sound_height (checked r hr) theta hn hA ordered score index
      (primesInBit anchor i) (moduliInBit anchor j r) (D9Terminal.unitWeight anchor i) sieveSign
      (D9Terminal.prime_box wide hi) (D9Terminal.modulus_box r)
      (fun _ hp => (D9Terminal.prime_mem wide hi hp).1)
      (fun _ hd => HighMarkedRosser.squarefree (mem_filter.mp hd).1)
      (fun _ hp => D9Terminal.unitWeight_abs wide hi hp)
      (fun d _ => sieveSign_abs_le d) primeCount (densities r hr)
  have mark_nonneg : 0 ≤ value (markWord anchor i) := by unfold value; positivity
  have words_bound : value (markWord anchor i)*(value (normalizationWord anchor)*value sumWord) ≤
      value (sharpWeightedMarkedWord anchor i j density methods) :=
    (mul_le_mul_of_nonneg_left (productWord_sound _ _) mark_nonneg).trans (productWord_sound _ _)
  refine (marked_sound_of_real_total theta wide hn hi validLevel total).trans ?_
  rw [show value (markWord anchor i)*(value (normalizationWord anchor)*(g*value sumWord)) =
    g*(value (markWord anchor i)*(value (normalizationWord anchor)*value sumWord)) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left words_bound (heightDecay_pos _ _).le)
    (D9Terminal.volume_nonneg anchor n)

#print axioms sharp_weighted_marked_sound_height

end OppermannP2.D9CoarseProfile
