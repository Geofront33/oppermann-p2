import OppermannP2.Analytic.AdaptiveFirstMark
import OppermannP2.Analytic.AdaptiveFirstLedger
import OppermannP2.Analytic.AdaptiveProfileSeeds

/-! Upward-rounded harmonic costs and the conversion to a marked cofactor
bound for any prime block in the first physical D9 lane. -/

namespace OppermannP2.AdaptiveMarkedHarmonic

open Finset
open LegendreP2.BlockSieve (V V_pos)
open LegendreP2.DyadicPrimeMass (boundary Theta4)
open AdaptiveFirstMark (weight)
open AdaptiveWords (profileValue)
open AdaptiveProfileSeeds (profileProduct profileProduct_sound)
open HalfTable (scale halfTableVolume quarterPrefix)

noncomputable section

def harmonicWord (lo hi roundedError : ℕ) : ℕ :=
  profileProduct (FinePrimeMass.weightedUpper scale lo hi (4*955)) (scale+roundedError)

private theorem reciprocal_word (theta : Theta4) {lo hi : ℕ}
    (ordered : lo < hi) (span : hi ≤ lo+16) (minLog : 26 ≤ 69*lo/1600) (cutoff : hi ≤ 4*955) :
    (∑ p ∈ FinePrimeMass.block lo hi, weight p/(p:ℝ)) ≤
      profileValue (FinePrimeMass.weightedUpper scale lo hi (4*955)) := by
  have mass := FinePrimeMass.rounded_mark_block_score theta
    (Q := scale) (Y := 955) (by decide) ordered span minLog cutoff
  unfold profileValue
  rw [show (2:ℝ)^43 = (scale:ℝ) by norm_num [scale]]
  apply (le_div_iff₀ (by norm_num [scale] : (0:ℝ) < scale)).mpr
  simpa only [mul_comm, weight, Nat.cast_ofNat] using mass

/-- The coefficient for a marked bit is its weighted reciprocal word times
one plus the upward-rounded directed relative-error word. -/
theorem harmonic_word (theta : Theta4) {lo hi e : ℕ}
    (ordered : lo < hi) (span : hi ≤ lo+16) (minLog : 26 ≤ 69*lo/1600) (cutoff : hi ≤ 4*955) :
    (∑ p ∈ FinePrimeMass.block lo hi, weight p/(p:ℝ)) * (1+profileValue e) ≤
      profileValue (harmonicWord lo hi e) := by
  have factor : profileValue (scale+e) = 1+profileValue e := by
    unfold profileValue
    rw [Nat.cast_add,add_div]
    norm_num [scale]
  rw [←factor]
  apply le_trans _ (profileProduct_sound _ _)
  exact mul_le_mul_of_nonneg_right (reciprocal_word theta ordered span minLog cutoff)
    (by unfold profileValue; positivity)

/-- A harmonic word and one absolute spatial word give the marked cofactor
price at every half and at any level of its chosen bracket. -/
theorem cofactor_word (theta : Theta4) (n A : ℕ) {lo hi j e spatial : ℕ}
    (ordered : lo < hi) (span : hi ≤ lo+16) (minLog : 26 ≤ 69*lo/1600) (cutoff : hi ≤ 4*955)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows)
    (relative : AdaptiveSupport.harmonic (rows true j) - V (quarterPrefix 190) ≤
      V (quarterPrefix 190) * profileValue e)
    (rect : |halfTentRectangle n A (FinePrimeMass.block lo hi) (AdaptiveWindow.moduli (rows true j))
      weight AdaptiveWindow.sign| ≤ profileValue spatial * halfTableVolume n 190) :
    AdaptiveFirstLedger.MarkBlockBound n A lo hi (harmonicWord lo hi e + spatial) := by
  let P := FinePrimeMass.block lo hi
  let W := halfTableVolume n 190
  let m := ∑ p ∈ P, weight p/(p:ℝ)
  let g := ∑ p ∈ P, weight p * SieveMass.cofactorMass n A p (boundary 190)
  have small : 16 < lo := by omega
  have score {p : ℕ} (hp : p ∈ P) : SievePointwise.score p ≤ 955 := by
    have h := FineD9.block_score small ordered.le hp
    have hiR : (hi:ℝ) ≤ 4*955 := by exact_mod_cast cutoff
    linarith only [h,hiR]
  have weightNonneg {p : ℕ} (hp : p ∈ P) : 0 ≤ weight p := by
    unfold weight
    linarith only [score hp]
  have wk : 0 ≤ W := mul_nonneg (Nat.cast_nonneg _)
    (V_pos (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)).le
  have bound := AdaptiveWindow.weighted_cofactor_error (z := boundary 190) n A j true P weight
    (fun _ hp => weightNonneg hp) brackets
    (by simpa only [AdaptiveBracket.direction, ite_true, one_mul, HalfTable.quarterPrefix] using relative)
  simp only [AdaptiveBracket.direction, ite_true, one_mul] at bound
  change g - (halfRadius n : ℝ)*m*V (quarterPrefix 190) ≤
    (halfRadius n : ℝ)*m*V (quarterPrefix 190)*profileValue e + _ at bound
  have raw : g ≤ W * (m*(1+profileValue e)) + profileValue spatial * W := by
    have next := bound.trans (add_le_add le_rfl rect)
    unfold W halfTableVolume
    unfold W halfTableVolume at next
    linarith only [next]
  have priced := raw.trans (add_le_add
    (mul_le_mul_of_nonneg_left (harmonic_word theta ordered span minLog cutoff (e := e)) wk) le_rfl)
  let fee (p : ℕ) := max 0 ((955:ℝ)-SievePointwise.score p) *
    SieveMass.cofactorMass n A p (boundary 190)
  have chargeEq (p : ℕ) (hp : p ∈ P) :
      fee p = 955*(weight p * SieveMass.cofactorMass n A p (boundary 190)) := by
    unfold fee
    rw [max_eq_right (sub_nonneg.mpr (score hp)), ←mul_assoc]
    unfold weight
    ring
  change (scale:ℝ) * (∑ p ∈ P, fee p) ≤ _
  calc
    _ = (scale:ℝ)*955*g := by
      rw [mul_assoc]
      apply congrArg (fun x : ℝ => (scale:ℝ)*x)
      unfold g
      rw [mul_sum]
      exact sum_congr rfl chargeEq
    _ ≤ (scale:ℝ)*955*(W*profileValue (harmonicWord lo hi e) + profileValue spatial*W) :=
      mul_le_mul_of_nonneg_left priced (by positivity)
    _ = _ := by
      change _ = ((harmonicWord lo hi e + spatial : ℕ):ℝ)*955*W
      rw [Nat.cast_add]
      unfold profileValue
      norm_num [scale]
      ring

/-- Checked weighted reciprocal and harmonic words for the score-48 bin. -/
theorem second_words : FinePrimeMass.weightedUpper scale 768 784 (4*955) = 144673395683 ∧
    harmonicWord 768 784 65625966020 = 145752776191 := by decide +kernel

/-- Exact harmonic price for the second marked bin. The relative-error input
uses level 832. -/
theorem second_cofactor_word (theta : Theta4) (n A : ℕ) {spatial : ℕ}
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows)
    (relative : AdaptiveSupport.harmonic (rows true 832) - V (quarterPrefix 190) ≤
      V (quarterPrefix 190) * profileValue 65625966020)
    (rect : |halfTentRectangle n A (FinePrimeMass.block 768 784) (AdaptiveWindow.moduli (rows true 832))
      weight AdaptiveWindow.sign| ≤ profileValue spatial * halfTableVolume n 190) :
    AdaptiveFirstLedger.MarkBlockBound n A 768 784 (145752776191 + spatial) := by
  rw [←second_words.2]
  exact cofactor_word theta n A (by decide) (by decide) (by decide) (by decide) brackets relative rect

end
end OppermannP2.AdaptiveMarkedHarmonic
