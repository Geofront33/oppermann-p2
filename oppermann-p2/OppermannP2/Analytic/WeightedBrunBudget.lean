import OppermannP2.Analytic.WeightedBrunFourier
import OppermannP2.Analytic.BrunBudget

/-! Normalize the weighted D7 rectangle at a certified quarter-score. -/

namespace OppermannP2.WeightedBrunBudget

open Finset Real BrunBudget BrunLag BrunRectangle WeightedAxisNorms WeightedBrunLags WeightedBrunFourier
open private BrunBudget.binaryPower_sub BrunBudget.binaryPower_nat from OppermannP2.Analytic.BrunBudgetGeometry
open private BrunBudget.score_to_sqrt BrunBudget.diagonal_geometry BrunBudget.positive_geometry
  BrunBudget.negative_geometry from OppermannP2.Analytic.BrunBudgetGeometry

noncomputable section

theorem quarter_score_shifted {n A p t j a : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (hj : j ≤ p)
    (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico (2^t) (2*2^t)) (bbox : B ⊆ Ico (2^p) (2*2^p))
    {ρ τ α β ρLow τLow dilation factor growth : ℝ}
    (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (lowRho : 0 ≤ ρLow) (lowTau : 0 ≤ τLow)
    (dilation_ge : 1 ≤ dilation) (factor_nn : 0 ≤ factor) (highFits : 1 ≤ factor*dilation)
    (growth_ge : 1 ≤ growth) (grows : Real.sqrt dilation ≤ growth^2)
    (lowFits : ρLow*τLow ≤ (factor/dilation)^2*(ρ*τ))
    (mlo : (∑ m ∈ M, lowSq ((2^t:ℕ):ℝ) m * (w m)^2) ≤ τLow*((2^t:ℕ):ℝ))
    (mhi : (∑ m ∈ M, highSq ((2^t:ℕ):ℝ) m * (w m)^2) ≤ τ*((2^t:ℕ):ℝ))
    (blo : (∑ d ∈ B, lowSq ((2^p:ℕ):ℝ) d * (c d)^2) ≤ ρLow*((2^p:ℕ):ℝ))
    (bhi : (∑ d ∈ B, highSq ((2^p:ℕ):ℝ) d * (c d)^2) ≤ ρ*((2^p:ℕ):ℝ))
    (hpos : ∀ u ∈ B, ∑ d ∈ forwardLags B (2^j) u, positiveWeight ((2^j:ℕ):ℝ) d ≤ α*((2^j:ℕ):ℝ))
    (hposBack : ∀ u ∈ B, ∑ d ∈ backwardLags B (2^j) u, positiveWeight ((2^j:ℕ):ℝ) d ≤ α*((2^j:ℕ):ℝ))
    (hneg : ∀ u ∈ B, ∑ d ∈ forwardLags B (2^j) u, negativeWeight ((2^j:ℕ):ℝ) d ≤ β*Real.sqrt ((2^j:ℕ):ℝ))
    (hnegBack : ∀ u ∈ B, ∑ d ∈ backwardLags B (2^j) u, negativeWeight ((2^j:ℕ):ℝ) d ≤ β*Real.sqrt ((2^j:ℕ):ℝ)) :
    let X := (n:ℝ)^2+2*n
    |halfTentRectangle n A M B w c|/Real.sqrt X ≤
      (factor*growth)*(Real.sqrt (ρ*τ) * (lengthFactor p j *
        Real.sqrt (diagonalPart p t j a ^ 2 + positivePart p t j a α ^ 2 + negativePart p t j a β ^ 2))) := by
  intro X
  let S := Real.sqrt X
  let L := binaryPower ((a:ℝ)/8)
  let T := (2^t:ℕ)
  let P := (2^p:ℕ)
  let R := (2^j:ℕ)
  have Lp : 0 < L := binaryPower_pos _
  have LS : L ≤ S := BrunBudget.score_to_sqrt n a score
  have Snon := Lp.le.trans LS
  have bound := halfTent_rectangle_D7_shifted_normalized hn hA (T:=T) (P:=P) (R:=R)
    (by dsimp [T]; positivity) (by dsimp [R]; positivity)
    (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hj) M B w c mbox bbox hρ hτ hα hβ
    lowRho lowTau dilation_ge factor_nn highFits growth_ge grows lowFits
    mlo mhi blo bhi hpos hposBack hneg hnegBack
  change |halfTentRectangle n A M B w c|/S ≤
    (factor*growth)*(Real.sqrt (ρ*τ*(1+(R:ℝ)/P)) *
      Real.sqrt ((2.55:ℝ)^2*(((T:ℝ)*P)^2/R)/S^2 +
        (9.72:ℝ)^2*(α*(T:ℝ)*P^2*Real.sqrt ((R:ℝ)/P))/(S*Real.sqrt S) +
        (26.20:ℝ)^2*(β*((T:ℝ)*P)^2*Real.sqrt ((P:ℝ)/R))/(S^2*Real.sqrt S))) at bound
  have root := Real.sqrt_le_sqrt LS
  have square := pow_le_pow_left₀ Lp.le LS 2
  have d0 := div_le_div_of_nonneg_left
    (show 0 ≤ (2.55:ℝ)^2*(((T:ℝ)*P)^2/R) by positivity) (by positivity) square
  have d1 := div_le_div_of_nonneg_left
    (show 0 ≤ (9.72:ℝ)^2*(α*(T:ℝ)*P^2*Real.sqrt ((R:ℝ)/P)) by positivity) (by positivity)
    (mul_le_mul LS root (Real.sqrt_nonneg _) Snon)
  have d2 := div_le_div_of_nonneg_left
    (show 0 ≤ (26.20:ℝ)^2*(β*((T:ℝ)*P)^2*Real.sqrt ((P:ℝ)/R)) by positivity) (by positivity)
    (mul_le_mul square root (Real.sqrt_nonneg _) (sq_nonneg _))
  rw [BrunBudget.diagonal_geometry p t j a] at d0
  rw [BrunBudget.positive_geometry p t j a α hα] at d1
  rw [BrunBudget.negative_geometry p t j a β hβ] at d2
  have geometric := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add (add_le_add d0 d1) d2))
    (Real.sqrt_nonneg (ρ*τ*(1+(R:ℝ)/P)))
  refine bound.trans ((mul_le_mul_of_nonneg_left geometric
    (mul_nonneg factor_nn (zero_le_one.trans growth_ge))).trans_eq ?_)
  rw [Real.sqrt_mul (mul_nonneg hρ hτ)]
  have ratio : (R:ℝ)/P = binaryPower ((j:ℝ)-p) := by
    dsimp [R,P]
    rw [BrunBudget.binaryPower_nat j,BrunBudget.binaryPower_nat p,BrunBudget.binaryPower_sub]
  rw [ratio,lengthFactor]
  ring

theorem quarter_score {n A p t j a : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (hj : j ≤ p)
    (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico (2^t) (2*2^t)) (bbox : B ⊆ Ico (2^p) (2*2^p))
    {ρ τ α β : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (mlo : (∑ m ∈ M, lowSq ((2^t:ℕ):ℝ) m * (w m)^2) ≤ τ*((2^t:ℕ):ℝ))
    (mhi : (∑ m ∈ M, highSq ((2^t:ℕ):ℝ) m * (w m)^2) ≤ τ*((2^t:ℕ):ℝ))
    (blo : (∑ d ∈ B, lowSq ((2^p:ℕ):ℝ) d * (c d)^2) ≤ ρ*((2^p:ℕ):ℝ))
    (bhi : (∑ d ∈ B, highSq ((2^p:ℕ):ℝ) d * (c d)^2) ≤ ρ*((2^p:ℕ):ℝ))
    (hpos : ∀ u ∈ B, ∑ d ∈ forwardLags B (2^j) u, positiveWeight ((2^j:ℕ):ℝ) d ≤ α*((2^j:ℕ):ℝ))
    (hposBack : ∀ u ∈ B, ∑ d ∈ backwardLags B (2^j) u, positiveWeight ((2^j:ℕ):ℝ) d ≤ α*((2^j:ℕ):ℝ))
    (hneg : ∀ u ∈ B, ∑ d ∈ forwardLags B (2^j) u, negativeWeight ((2^j:ℕ):ℝ) d ≤ β*Real.sqrt ((2^j:ℕ):ℝ))
    (hnegBack : ∀ u ∈ B, ∑ d ∈ backwardLags B (2^j) u, negativeWeight ((2^j:ℕ):ℝ) d ≤ β*Real.sqrt ((2^j:ℕ):ℝ)) :
    let X := (n:ℝ)^2+2*n
    |halfTentRectangle n A M B w c|/Real.sqrt X ≤
      Real.sqrt (ρ*τ) * (lengthFactor p j *
        Real.sqrt (diagonalPart p t j a ^ 2 + positivePart p t j a α ^ 2 + negativePart p t j a β ^ 2)) := by
  simpa only [one_mul] using quarter_score_shifted hn hA hj score M B w c mbox bbox
    hρ hτ hα hβ hρ hτ (by norm_num : (1:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (1:ℝ) ≤ 1*1) (by norm_num : (1:ℝ) ≤ 1)
    (by norm_num : Real.sqrt (1:ℝ) ≤ 1^2) (by simp : ρ*τ ≤ ((1:ℝ)/1)^2*(ρ*τ))
    mlo mhi blo bhi hpos hposBack hneg hnegBack

/-- Archived weighted D7 integer price. The prime-axis squared norm provides
the factor 0.77, after taking its square root. -/
def word (powers : Powers) (pos neg rho sigma : ℕ) : ℕ :=
  scaleWord (markedRectangleWord powers pos neg rho sigma) 77 100

private theorem quarter_score_word {p t j a : ℕ} {ρ τ α β : ℝ}
    {powers : Powers} {pos neg rho sigma : ℕ}
    (checked : ValidPowers p t j a powers) (hp : α ≤ value pos) (hm : β ≤ value neg)
    (joint : ρ*τ ≤ 0.59*(value rho*value sigma)) :
    Real.sqrt (ρ*τ)*(lengthFactor p j *
      Real.sqrt (diagonalPart p t j a ^ 2 + positivePart p t j a α ^ 2 + negativePart p t j a β ^ 2)) ≤
      value (word powers pos neg rho sigma) := by
  let outer := upperRoot (productWord rho sigma * unit)
  let part := rectangleWord powers pos neg
  have regular : sqrt (value rho * value sigma) ≤ value outer :=
    (sqrt_le_sqrt (productWord_sound _ _)).trans (rootWord_sound _)
  have radius : sqrt (0.59:ℝ) ≤ 0.77 := (sqrt_le_left (by norm_num)).mpr (by norm_num)
  have product : sqrt (ρ*τ) ≤ 0.77 * value outer := by
    apply (sqrt_le_sqrt joint).trans
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 0.59)]
    exact mul_le_mul radius regular (sqrt_nonneg _) (by norm_num)
  have geometry := rectangleWord_sound checked hp hm
  refine (mul_le_mul product geometry (by unfold lengthFactor; positivity)
    (by unfold value; positivity)).trans ?_
  calc
    _ = (77/100:ℝ) * (value outer * value part) := by ring
    _ ≤ (77/100:ℝ) * value (markedRectangleWord powers pos neg rho sigma) := by
      exact mul_le_mul_of_nonneg_left (productWord_sound _ _) (by norm_num)
    _ ≤ _ := scaleWord_sound _ 77 100 (by decide)

/-- Directed arithmetic for the archived weighted D7 branch. -/
theorem word_sound {n A p t j a : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (hj : j ≤ p)
    (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico (2^t) (2*2^t)) (bbox : B ⊆ Ico (2^p) (2*2^p))
    {ρ τ α β : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (mlo : (∑ m ∈ M, lowSq ((2^t:ℕ):ℝ) m * (w m)^2) ≤ τ*((2^t:ℕ):ℝ))
    (mhi : (∑ m ∈ M, highSq ((2^t:ℕ):ℝ) m * (w m)^2) ≤ τ*((2^t:ℕ):ℝ))
    (blo : (∑ d ∈ B, lowSq ((2^p:ℕ):ℝ) d * (c d)^2) ≤ ρ*((2^p:ℕ):ℝ))
    (bhi : (∑ d ∈ B, highSq ((2^p:ℕ):ℝ) d * (c d)^2) ≤ ρ*((2^p:ℕ):ℝ))
    (hpos : ∀ u ∈ B, ∑ d ∈ forwardLags B (2^j) u, positiveWeight ((2^j:ℕ):ℝ) d ≤ α*((2^j:ℕ):ℝ))
    (hposBack : ∀ u ∈ B, ∑ d ∈ backwardLags B (2^j) u, positiveWeight ((2^j:ℕ):ℝ) d ≤ α*((2^j:ℕ):ℝ))
    (hneg : ∀ u ∈ B, ∑ d ∈ forwardLags B (2^j) u, negativeWeight ((2^j:ℕ):ℝ) d ≤ β*Real.sqrt ((2^j:ℕ):ℝ))
    (hnegBack : ∀ u ∈ B, ∑ d ∈ backwardLags B (2^j) u, negativeWeight ((2^j:ℕ):ℝ) d ≤ β*Real.sqrt ((2^j:ℕ):ℝ))
    {powers : Powers} {pos neg rho sigma : ℕ} (checked : ValidPowers p t j a powers)
    (hp : α ≤ value pos) (hm : β ≤ value neg)
    (joint : ρ*τ ≤ 0.59 * (value rho * value sigma)) :
    |halfTentRectangle n A M B w c|/sqrt ((n:ℝ)^2+2*n) ≤ value (word powers pos neg rho sigma) := by
  have shape := quarter_score hn hA hj score M B w c mbox bbox hρ hτ hα hβ
    mlo mhi blo bhi hpos hposBack hneg hnegBack
  exact shape.trans (quarter_score_word checked hp hm joint)

/-- Apply the archived upward scale for the shifted low-frequency estimate. -/
def word_shifted (powers : Powers) (pos neg rho sigma : ℕ) : ℕ :=
  scaleWord (word powers pos neg rho sigma) 973 1000

theorem word_shifted_sound {n A p t j a : ℕ} (hn : 1999 ≤ n)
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
    (hneg : ∀ u ∈ B, ∑ d ∈ forwardLags B (2^j) u, negativeWeight ((2^j:ℕ):ℝ) d ≤ β*Real.sqrt ((2^j:ℕ):ℝ))
    (hnegBack : ∀ u ∈ B, ∑ d ∈ backwardLags B (2^j) u, negativeWeight ((2^j:ℕ):ℝ) d ≤ β*Real.sqrt ((2^j:ℕ):ℝ))
    {powers : Powers} {pos neg rho sigma : ℕ} (checked : ValidPowers p t j a powers)
    (hp : α ≤ value pos) (hm : β ≤ value neg)
    (joint : ρ*τ ≤ 0.59 * (value rho * value sigma)) :
    |halfTentRectangle n A M B w c|/sqrt ((n:ℝ)^2+2*n) ≤ value (word_shifted powers pos neg rho sigma) := by
  have rate : (0.858:ℝ) ≤ ((963/1000:ℝ)/(1039/1000))^2 := by norm_num
  have lowFits := lowProduct.trans (mul_le_mul_of_nonneg_right rate (mul_nonneg hρ hτ))
  have grows : sqrt (1039/1000:ℝ) ≤ (101/100:ℝ)^2 :=
    (sqrt_le_left (by norm_num)).mpr (by norm_num)
  have shifted := quarter_score_shifted hn hA hj score M B w c mbox bbox hρ hτ hα hβ lowRho lowTau
    (by norm_num : (1:ℝ) ≤ 1039/1000) (by norm_num : (0:ℝ) ≤ 963/1000)
    (by norm_num : (1:ℝ) ≤ (963/1000)*(1039/1000)) (by norm_num : (1:ℝ) ≤ 101/100) grows lowFits
    mlo mhi blo bhi hpos hposBack hneg hnegBack
  have budget := quarter_score_word checked hp hm joint
  refine shifted.trans ((mul_le_mul_of_nonneg_left budget (by norm_num)).trans ?_)
  exact (mul_le_mul_of_nonneg_right (by norm_num : (963/1000:ℝ)*(101/100) ≤ 973/1000)
    (by unfold value; positivity)).trans (scaleWord_sound _ 973 1000 (by decide))

def modeWord (separate : Bool) (powers : Powers) (pos neg rho sigma : ℕ) : ℕ :=
  if separate then word_shifted powers pos neg rho sigma else word powers pos neg rho sigma

theorem mode_word_sound {n A p t j a : ℕ} (separate : Bool) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (hj : j ≤ p)
    (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico (2^t) (2*2^t)) (bbox : B ⊆ Ico (2^p) (2*2^p))
    {ρ τ α β ρLow τLow : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (lowRho : 0 ≤ ρLow) (lowTau : 0 ≤ τLow)
    (oldLow : separate=false → ρLow=ρ ∧ τLow=τ)
    (newLow : separate=true → ρLow*τLow ≤ 0.858*(ρ*τ))
    (mlo : (∑ m ∈ M, lowSq ((2^t:ℕ):ℝ) m * (w m)^2) ≤ τLow*((2^t:ℕ):ℝ))
    (mhi : (∑ m ∈ M, highSq ((2^t:ℕ):ℝ) m * (w m)^2) ≤ τ*((2^t:ℕ):ℝ))
    (blo : (∑ d ∈ B, lowSq ((2^p:ℕ):ℝ) d * (c d)^2) ≤ ρLow*((2^p:ℕ):ℝ))
    (bhi : (∑ d ∈ B, highSq ((2^p:ℕ):ℝ) d * (c d)^2) ≤ ρ*((2^p:ℕ):ℝ))
    (hpos : ∀ u ∈ B, ∑ d ∈ forwardLags B (2^j) u, positiveWeight ((2^j:ℕ):ℝ) d ≤ α*((2^j:ℕ):ℝ))
    (hposBack : ∀ u ∈ B, ∑ d ∈ backwardLags B (2^j) u, positiveWeight ((2^j:ℕ):ℝ) d ≤ α*((2^j:ℕ):ℝ))
    (hneg : ∀ u ∈ B, ∑ d ∈ forwardLags B (2^j) u, negativeWeight ((2^j:ℕ):ℝ) d ≤ β*Real.sqrt ((2^j:ℕ):ℝ))
    (hnegBack : ∀ u ∈ B, ∑ d ∈ backwardLags B (2^j) u, negativeWeight ((2^j:ℕ):ℝ) d ≤ β*Real.sqrt ((2^j:ℕ):ℝ))
    {powers : Powers} {pos neg rho sigma : ℕ} (checked : ValidPowers p t j a powers)
    (hp : α ≤ value pos) (hm : β ≤ value neg)
    (joint : ρ*τ ≤ 0.59 * (value rho * value sigma)) :
    |halfTentRectangle n A M B w c|/sqrt ((n:ℝ)^2+2*n) ≤ value (modeWord separate powers pos neg rho sigma) := by
  by_cases separateNow : separate=true
  · rw [modeWord, ite_eq_left separateNow]
    exact word_shifted_sound hn hA hj score M B w c mbox bbox hρ hτ hα hβ
      lowRho lowTau (newLow separateNow) mlo mhi blo bhi hpos hposBack hneg hnegBack checked hp hm joint
  · rw [modeWord, ite_eq_right separateNow]
    obtain ⟨rhoEq,tauEq⟩ := oldLow (Bool.eq_false_of_not_eq_true separateNow)
    rw [tauEq] at mlo
    rw [rhoEq] at blo
    exact word_sound hn hA hj score M B w c mbox bbox hρ hτ hα hβ
      mlo mhi blo bhi hpos hposBack hneg hnegBack checked hp hm joint

#print axioms quarter_score_shifted
#print axioms word_shifted_sound
#print axioms mode_word_sound

end
end OppermannP2.WeightedBrunBudget
