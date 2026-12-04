import OppermannP2.Analytic.D9CoarseWeightedGeometry
import OppermannP2.Analytic.WeightedBrunSquarefreeRectangle

/-! Use squarefree modulus lags and Selberg prime lags in the weighted ledger. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget WeightedMarkedRectangle
open D9Terminal (Anchor lastBit markWord moduliInBit normalizationWord primesInBit)
open BrunMarkedAdapter (sieveSign sieveSign_abs_le)
open HalfTable (halfTableVolume)
open HighMarkedRosser (upperModuli weight)
open LegendreP2.DyadicPrimeMass (Theta4)
open private D9Terminal.prime_box D9Terminal.modulus_box D9Terminal.prime_count D9Terminal.prime_mem
  D9Terminal.unitWeight D9Terminal.unitWeight_abs from OppermannP2.Analytic.D9TerminalSpatial

def Method.sharpWeightedWord (m : Method) (i r density : ℕ) : ℕ :=
  let prime := primeWord i
  let modulus := modulusWord r density
  match m with
  | .ordinary shift powers =>
    WeightedBrunBudget.word powers (squarefreePositiveWord shift) (squarefreeNegativeWord shift) modulus prime
  | .prime shift powers _ =>
    WeightedBrunBudget.word powers (selbergPositiveWord shift) (selbergNegativeWord shift) prime modulus
  | method => method.weightedWord i r density

theorem Method.sharp_weighted_sound {n A i r a : ℕ} (m : Method) (valid : m.valid i r a)
    (theta : Theta4) (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (score : (2:ℕ)^a ≤ (n^2+2*n)^4) (hi : 47 ≤ i)
    (P D : Finset ℕ) (w c : ℕ → ℝ)
    (primeBox : P ⊆ Ico (2^i) (2*2^i)) (modulusBox : D ⊆ Ico (2^r) (2*2^r))
    (prime : ∀ p ∈ P, p.Prime) (squarefree : ∀ d ∈ D, Squarefree d)
    (primeWeight : ∀ p ∈ P, |w p| ≤ 1) (modulusWeight : ∀ d ∈ D, |c d| ≤ 1)
    {density : ℕ} (primeCount : (P.card:ℝ) ≤ value (primeWord i)*(2:ℝ)^i)
    (modulusCount : (D.card:ℝ) ≤ value density*(2:ℝ)^r) :
    |halfTentRectangle n A D P c w|/sqrt ((n:ℝ)^2+2*n) ≤ value (m.sharpWeightedWord i r density) := by
  have count : (D.card:ℝ) ≤ value density*((2^r:ℕ):ℝ) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using modulusCount
  have ordinary : |halfTentRectangle n A D P c w|/sqrt ((n:ℝ)^2+2*n) ≤
      value (m.weightedWord i r density) :=
    m.weighted_sound valid theta hn hA score hi P D w c primeBox modulusBox prime squarefree
      primeWeight modulusWeight primeCount modulusCount
  cases m with
  | early => exact ordinary
  | direct _ _ => exact ordinary
  | d6 _ _ => exact ordinary
  | ordinary shift powers =>
    exact d7_modulus_squarefree theta hn hA score hi valid.1 P D w c primeBox modulusBox
      prime squarefree primeWeight modulusWeight count valid.2
  | prime shift powers lag =>
    obtain ⟨_, positive, fits, cap, powers, _⟩ := valid
    exact d7_prime_selberg theta hn hA score hi positive fits cap P D w c primeBox modulusBox
      prime squarefree primeWeight modulusWeight count powers

def sharpWeightedMarkedWord (anchor : Anchor) (i j : ℕ) (density : ℕ → ℕ) (methods : ℕ → Method) : ℕ :=
  productWord (markWord anchor i) (productWord (normalizationWord anchor)
    (∑ r∈Icc 0 (lastBit j), (methods r).sharpWeightedWord i r (density r)))

def sharpWeightedMarkedWordWithEarly (anchor : Anchor) (i j skip : ℕ) (density : ℕ → ℕ)
    (methods : ℕ → Method) : ℕ :=
  productWord (markWord anchor i) (productWord (normalizationWord anchor)
    (skip+((List.range' skip (lastBit j+1-skip)).map fun r =>
      (methods r).sharpWeightedWord i r (density r)).sum))

theorem sharpWeightedMarkedWordWithEarly_eq {anchor : Anchor} {i j skip : ℕ} {density : ℕ → ℕ}
    {methods : ℕ → Method} (fits : skip ≤ lastBit j+1) (early : ∀ r < skip, methods r=.early) :
    sharpWeightedMarkedWordWithEarly anchor i j skip density methods=
      sharpWeightedMarkedWord anchor i j density methods := by
  let debit (r : ℕ) := (methods r).sharpWeightedWord i r (density r)
  have interval : Icc 0 (lastBit j)=Ico 0 (lastBit j+1) := by
    ext r
    simp only [mem_Icc,mem_Ico]
    omega
  have low : (∑ r∈Ico 0 skip,debit r)=skip := calc
    _ = ∑ _r∈Ico 0 skip,(1:ℕ) := by
      apply sum_congr rfl
      intro r hr
      simp only [debit,early r (mem_Ico.mp hr).2,Method.sharpWeightedWord,Method.weightedWord]
    _ = _ := by simp
  have high : (∑ r∈Ico skip (lastBit j+1),debit r)=
      ((List.range' skip (lastBit j+1-skip)).map debit).sum := by
    rw [←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1,Nat.add_sub_of_le fits]
  unfold sharpWeightedMarkedWord sharpWeightedMarkedWordWithEarly
  change productWord (markWord anchor i) (productWord (normalizationWord anchor)
    (skip+((List.range' skip (lastBit j+1-skip)).map debit).sum))=
      productWord (markWord anchor i) (productWord (normalizationWord anchor)
        (∑ r∈Icc 0 (lastBit j),debit r))
  rw [interval, ←sum_Ico_consecutive debit (Nat.zero_le _) fits,low,high]

theorem sharp_weighted_marked_sound {anchor : Anchor} {n A i j a : ℕ}
    (theta : Theta4) (wide : 160 ≤ anchor.cutoff) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (hi : i∈anchor.bits) (index : 47 ≤ i) (validLevel : 9 ≤ j)
    (density : ℕ → ℕ) (methods : ℕ → Method)
    (densities : ∀ r∈Icc 0 (lastBit j), ((moduliInBit anchor j r).card:ℝ) ≤ value (density r)*(2:ℝ)^r)
    (checked : ∀ r∈Icc 0 (lastBit j), (methods r).valid i r a) :
    |halfTentRectangle n A (upperModuli anchor.cutoff j) (primesInBit anchor i) sieveSign (weight anchor.mark)| ≤
      value (sharpWeightedMarkedWord anchor i j density methods)*halfTableVolume n anchor.cutoff := by
  unfold sharpWeightedMarkedWord
  apply marked_sound_of_total theta wide hn hi validLevel
  have primeCount : ((primesInBit anchor i).card:ℝ) ≤ value (primeWord i)*(2:ℝ)^i := by
    simpa only [primeWord, D9TerminalFirst.primeDensityWord, Nat.cast_pow, Nat.cast_ofNat] using
      D9Terminal.prime_count theta wide hi
  rw [show value (∑ r∈Icc 0 (lastBit j), (methods r).sharpWeightedWord i r (density r)) =
      ∑ r∈Icc 0 (lastBit j), value ((methods r).sharpWeightedWord i r (density r)) by simp [value, sum_div]]
  apply sum_le_sum
  intro r hr
  exact (methods r).sharp_weighted_sound (checked r hr) theta hn hA score index
    (primesInBit anchor i) (moduliInBit anchor j r) (D9Terminal.unitWeight anchor i) sieveSign
    (D9Terminal.prime_box wide hi) (D9Terminal.modulus_box r)
    (fun _ hp => (D9Terminal.prime_mem wide hi hp).1)
    (fun _ hd => HighMarkedRosser.squarefree (mem_filter.mp hd).1)
    (fun _ hp => D9Terminal.unitWeight_abs wide hi hp)
    (fun d _ => sieveSign_abs_le d) primeCount (densities r hr)

#print axioms sharp_weighted_marked_sound

end OppermannP2.D9CoarseProfile
