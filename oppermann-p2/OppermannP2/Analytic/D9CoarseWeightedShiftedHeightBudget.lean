import OppermannP2.Analytic.D9CoarseWeightedHeightBudget

/-! Transfer a shifted weighted D7 price to later quarter scores. -/

namespace OppermannP2.WeightedBrunBudget

open Finset Real BrunBudget BrunLag BrunRectangle WeightedAxisNorms WeightedBrunLags
open private quarter_score_word from OppermannP2.Analytic.WeightedBrunBudget

theorem word_shifted_sound_height {n A p t j a₀ a : ℕ} (hn : 1999 ≤ n) (ordered : a₀≤a)
    (hA : A=n^2 ∨ A=n*(n+1)) (hj : j ≤ p)
    (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico (2^t) (2*2^t)) (bbox : B ⊆ Ico (2^p) (2*2^p))
    {ρ τ α β ρLow τLow : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (lowRho : 0 ≤ ρLow) (lowTau : 0 ≤ τLow) (lowProduct : ρLow*τLow ≤ 0.858*(ρ*τ))
    (mlo : (∑ m ∈ M, lowSq ((2^t:ℕ):ℝ) m * (w m)^2) ≤ τLow*((2^t:ℕ):ℝ))
    (mhi : (∑ m ∈ M, highSq ((2^t:ℕ):ℝ) m * (w m)^2) ≤ τ*((2^t:ℕ):ℝ))
    (blo : (∑ d ∈ B, lowSq ((2^p:ℕ):ℝ) d * (c d)^2) ≤ ρLow*((2^p:ℕ):ℝ))
    (bhi : (∑ d ∈ B, highSq ((2^p:ℕ):ℝ) d * (c d)^2) ≤ ρ*((2^p:ℕ):ℝ))
    (hpos : ∀ u ∈ B, ∑ d ∈ forwardLags B (2^j) u, positiveWeight ((2^j:ℕ):ℝ) d ≤ α*((2^j:ℕ):ℝ))
    (hposBack : ∀ u ∈ B, ∑ d ∈ backwardLags B (2^j) u, positiveWeight ((2^j:ℕ):ℝ) d ≤ α*((2^j:ℕ):ℝ))
    (hneg : ∀ u ∈ B, ∑ d ∈ forwardLags B (2^j) u, negativeWeight ((2^j:ℕ):ℝ) d ≤ β*sqrt ((2^j:ℕ):ℝ))
    (hnegBack : ∀ u ∈ B, ∑ d ∈ backwardLags B (2^j) u, negativeWeight ((2^j:ℕ):ℝ) d ≤ β*sqrt ((2^j:ℕ):ℝ))
    {powers : Powers} {pos neg rho sigma : ℕ} (checked : ValidPowers p t j a₀ powers)
    (hp : α ≤ value pos) (hm : β ≤ value neg)
    (joint : ρ*τ ≤ 0.59*(value rho*value sigma)) :
    |halfTentRectangle n A M B w c|/sqrt ((n:ℝ)^2+2*n) ≤
      heightDecay a₀ a*value (word_shifted powers pos neg rho sigma) := by
  have rate : (0.858:ℝ) ≤ ((963/1000:ℝ)/(1039/1000))^2 := by norm_num
  have lowFits := lowProduct.trans (mul_le_mul_of_nonneg_right rate (mul_nonneg hρ hτ))
  have grows : sqrt (1039/1000:ℝ) ≤ (101/100:ℝ)^2 :=
    (sqrt_le_left (by norm_num)).mpr (by norm_num)
  have shifted := quarter_score_shifted hn hA hj score M B w c mbox bbox hρ hτ hα hβ lowRho lowTau
    (by norm_num : (1:ℝ) ≤ 1039/1000) (by norm_num : (0:ℝ) ≤ 963/1000)
    (by norm_num : (1:ℝ) ≤ (963/1000)*(1039/1000)) (by norm_num : (1:ℝ) ≤ 101/100) grows
    lowFits mlo mhi blo bhi hpos hposBack hneg hnegBack
  let g := heightDecay a₀ a
  have gn : 0 ≤ g := (heightDecay_pos a₀ a).le
  have drop := BrunLedger.price_height_decay (i:=p) (r:=t) (b:=j) true ordered α β
  change lengthFactor p j * sqrt (diagonalPart p t j a ^ 2 + positivePart p t j a α ^ 2 +
    negativePart p t j a β ^ 2) ≤ _ at drop
  have anchor := quarter_score_word checked hp hm joint
  have price : sqrt (ρ*τ) * (lengthFactor p j * sqrt (diagonalPart p t j a ^ 2 +
      positivePart p t j a α ^ 2 + negativePart p t j a β ^ 2)) ≤
      g * value (word powers pos neg rho sigma) := by
    calc
      _ ≤ sqrt (ρ*τ) * (g * BrunLedger.price true p t j a₀ α β) :=
        mul_le_mul_of_nonneg_left drop (sqrt_nonneg _)
      _ = g * (sqrt (ρ*τ) * BrunLedger.price true p t j a₀ α β) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left anchor gn
  refine shifted.trans ((mul_le_mul_of_nonneg_left price (by norm_num)).trans ?_)
  calc
    _ = g * (((963/1000:ℝ)*(101/100))*value (word powers pos neg rho sigma)) := by ring
    _ ≤ g * ((973/1000:ℝ)*value (word powers pos neg rho sigma)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by norm_num) (by unfold value; positivity)) gn
    _ ≤ _ := mul_le_mul_of_nonneg_left (scaleWord_sound _ 973 1000 (by decide)) gn

#print axioms word_shifted_sound_height

end OppermannP2.WeightedBrunBudget
