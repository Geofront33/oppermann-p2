import OppermannP2.Analytic.D9CoarseWeightedGeometry
import OppermannP2.Analytic.D9CoarseWeightedHeightRectangles
import OppermannP2.Analytic.D9CoarseDirectHeight
import OppermannP2.Analytic.D9RunDualQuarterPrice

/-! Transfer a weighted marked-prime ledger to later quarter scores. -/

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

theorem Method.weighted_sound_height {n A i r L a : ℕ} (m : Method) (valid : m.valid i r (4*L))
    (theta : Theta4) (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (ordered : 4*L≤a) (score : (2:ℕ)^a ≤ (n^2+2*n)^4) (hi : 47 ≤ i)
    (P D : Finset ℕ) (w c : ℕ → ℝ)
    (primeBox : P ⊆ Ico (2^i) (2*2^i)) (modulusBox : D ⊆ Ico (2^r) (2*2^r))
    (prime : ∀ p ∈ P, p.Prime) (squarefree : ∀ d ∈ D, Squarefree d)
    (primeWeight : ∀ p ∈ P, |w p| ≤ 1) (modulusWeight : ∀ d ∈ D, |c d| ≤ 1)
    {density : ℕ} (primeCount : (P.card:ℝ) ≤ value (primeWord i)*(2:ℝ)^i)
    (modulusCount : (D.card:ℝ) ≤ value density*(2:ℝ)^r) :
    |halfTentRectangle n A D P c w|/sqrt ((n:ℝ)^2+2*n) ≤
      heightDecay (4*L) a*value (m.weightedWord i r density) := by
  have count : (D.card:ℝ) ≤ value density*((2^r:ℕ):ℝ) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using modulusCount
  cases m with
  | early =>
    have small : 43+2*(r+i)+2≤L := by
      change 43+2*(r+i)+2≤(4*L)/4 at valid
      omega
    exact early_modulus_cell_quarter hn ordered small score D P c w modulusBox primeBox modulusWeight primeWeight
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
    exact d7_modulus_height theta hn ordered hA score hi valid.1 P D w c primeBox modulusBox
      prime squarefree primeWeight modulusWeight count valid.2
  | prime shift powers lag =>
    obtain ⟨_, positive, fits, cap, powers, lag⟩ := valid
    exact d7_prime_height theta hn ordered hA score hi positive fits cap P D w c primeBox modulusBox
      prime squarefree primeWeight modulusWeight count powers lag

theorem weighted_marked_sound_height {anchor : Anchor} {n A i j L a : ℕ}
    (theta : Theta4) (wide : 160 ≤ anchor.cutoff) (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (ordered : 4*L≤a) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (hi : i∈anchor.bits) (index : 47 ≤ i) (validLevel : 9 ≤ j)
    (density : ℕ → ℕ) (methods : ℕ → Method)
    (densities : ∀ r∈Icc 0 (lastBit j), ((moduliInBit anchor j r).card:ℝ) ≤ value (density r)*(2:ℝ)^r)
    (checked : ∀ r∈Icc 0 (lastBit j), (methods r).valid i r (4*L)) :
    |halfTentRectangle n A (upperModuli anchor.cutoff j) (primesInBit anchor i) sieveSign (weight anchor.mark)| ≤
      heightDecay (4*L) a*value (weightedMarkedWord anchor i j density methods)*halfTableVolume n anchor.cutoff := by
  let g := heightDecay (4*L) a
  let sumWord := ∑ r∈Icc 0 (lastBit j), (methods r).weightedWord i r (density r)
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
    exact (methods r).weighted_sound_height (checked r hr) theta hn hA ordered score index
      (primesInBit anchor i) (moduliInBit anchor j r) (D9Terminal.unitWeight anchor i) sieveSign
      (D9Terminal.prime_box wide hi) (D9Terminal.modulus_box r)
      (fun _ hp => (D9Terminal.prime_mem wide hi hp).1)
      (fun _ hd => HighMarkedRosser.squarefree (mem_filter.mp hd).1)
      (fun _ hp => D9Terminal.unitWeight_abs wide hi hp)
      (fun d _ => sieveSign_abs_le d) primeCount (densities r hr)
  have mark_nonneg : 0 ≤ value (markWord anchor i) := by unfold value; positivity
  have words_bound : value (markWord anchor i)*(value (normalizationWord anchor)*value sumWord) ≤
      value (weightedMarkedWord anchor i j density methods) :=
    (mul_le_mul_of_nonneg_left (productWord_sound _ _) mark_nonneg).trans (productWord_sound _ _)
  refine (marked_sound_of_real_total theta wide hn hi validLevel total).trans ?_
  rw [show value (markWord anchor i)*(value (normalizationWord anchor)*(g*value sumWord)) =
    g*(value (markWord anchor i)*(value (normalizationWord anchor)*value sumWord)) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left words_bound (heightDecay_pos _ _).le)
    (D9Terminal.volume_nonneg anchor n)

#print axioms weighted_marked_sound_height

end OppermannP2.D9CoarseProfile
