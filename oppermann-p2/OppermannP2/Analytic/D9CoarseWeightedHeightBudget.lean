import OppermannP2.Analytic.WeightedMarkedRectangle
import OppermannP2.Analytic.BrunHeightDecay

/-! Keep the directed words of a weighted rectangle at its earlier score. -/

namespace OppermannP2.WeightedD6Budget

open Finset Real BrunBudget WeightedAxisNorms WeightedD6Mode
open private BrunBudget.height_powers from OppermannP2.Analytic.BrunHeightDecay
open private nonnegative plus from OppermannP2.Analytic.WeightedD6Budget

theorem word_sound_height {n A p t a₀ a : ℕ} (hn : 1999 ≤ n) (ordered : a₀≤a)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico (2^t) (2*2^t)) (bbox : B ⊆ Ico (2^p) (2*2^p))
    {rho normM normB : ℕ} {τ η : ℝ} (hτ : 0 ≤ τ) (hη : 0 ≤ η)
    (mlo : (∑ m ∈ M, lowSq ((2^t:ℕ):ℝ) m*(w m)^2) ≤ τ*((2^t:ℕ):ℝ))
    (mhi : (∑ m ∈ M, highSq ((2^t:ℕ):ℝ) m*(w m)^2) ≤ τ*((2^t:ℕ):ℝ))
    (blo : (∑ d ∈ B, lowSq ((2^p:ℕ):ℝ) d*(c d)^2) ≤ η*((2^p:ℕ):ℝ))
    (bhi : (∑ d ∈ B, highSq ((2^p:ℕ):ℝ) d*(c d)^2) ≤ η*((2^p:ℕ):ℝ))
    (bcount : (B.card:ℝ) ≤ value rho*((2^p:ℕ):ℝ))
    (joint : η*τ ≤ 0.59*(value normM*value normB))
    {powers : Powers} (checked : ValidPowers p t p a₀ powers) :
    |halfTentRectangle n A M B w c|/sqrt ((n:ℝ)^2+2*n) ≤ heightDecay a₀ a*value (word powers rho normM normB) := by
  let d := scaleWord powers.diagonal 255 100
  let p1 := scaleWord powers.positive 66 10
  let p2 := scaleWord powers.negative 2782 100
  let R := upperRoot (rho*unit)
  let R' := upperRoot (R*unit)
  let U := upperRoot (productWord normM normB*unit)
  have hd : 2.55*binaryPower ((diagonalNumerator p t p a₀:ℝ)/8) ≤ value d :=
    (mul_le_mul_of_nonneg_left (powerWord_sound (by decide) checked.1) (by norm_num)).trans
      (by
        rw [show (2.55:ℝ)=255/100 by norm_num]
        exact scaleWord_sound powers.diagonal 255 100 (by decide))
  have hp1 : 6.60*binaryPower ((positiveNumerator p t p a₀:ℝ)/32) ≤ value p1 :=
    (mul_le_mul_of_nonneg_left (powerWord_sound (by decide) checked.2.1) (by norm_num)).trans
      (by
        rw [show (6.60:ℝ)=66/10 by norm_num]
        exact scaleWord_sound powers.positive 66 10 (by decide))
  have hp2 : 27.82*binaryPower ((negativeNumerator p t p a₀:ℝ)/32) ≤ value p2 :=
    (mul_le_mul_of_nonneg_left (powerWord_sound (by decide) checked.2.2.1) (by norm_num)).trans
      (by
        rw [show (27.82:ℝ)=2782/100 by norm_num]
        exact scaleWord_sound powers.negative 2782 100 (by decide))
  have hr : sqrt (value rho) ≤ value R := rootWord_sound _
  have hq : (value rho)^(1/4:ℝ) ≤ value R' := by
    rw [show (value rho)^(1/4:ℝ)=sqrt (sqrt (value rho)) by
      rw [sqrt_eq_rpow,sqrt_eq_rpow,←rpow_mul (nonnegative _)]; norm_num]
    exact (sqrt_le_sqrt hr).trans (rootWord_sound _)
  have hU : sqrt (value normM*value normB) ≤ value U :=
    (sqrt_le_sqrt (productWord_sound normM normB)).trans (rootWord_sound _)
  have middle : 6.60*sqrt (value rho)*binaryPower ((positiveNumerator p t p a₀:ℝ)/32) ≤
      value (productWord R p1) := by
    rw [mul_assoc,mul_left_comm (6.60:ℝ)]
    exact (mul_le_mul hr hp1 (by unfold binaryPower; positivity) (nonnegative _)).trans (productWord_sound _ _)
  have last : 27.82*(value rho)^(1/4:ℝ)*binaryPower ((negativeNumerator p t p a₀:ℝ)/32) ≤
      value (productWord R' p2) := by
    rw [mul_assoc,mul_left_comm (27.82:ℝ)]
    exact (mul_le_mul hq hp2 (by unfold binaryPower; positivity) (nonnegative _)).trans (productWord_sound _ _)
  have vals := normalized hn hA score M B w c mbox bbox (nonnegative rho) hτ hη
    mlo mhi blo bhi bcount
  have scale : sqrt (0.59:ℝ)*penalty ≤ 0.80 := by
    unfold penalty
    rw [←sqrt_mul (by norm_num : (0:ℝ)≤0.59)]
    apply (sqrt_le_left (by norm_num)).mpr
    have two : sqrt 2 ≤ (1.415:ℝ) := (sqrt_le_left (by norm_num)).mpr (by norm_num)
    nlinarith only [two]
  have outer : sqrt (η*τ)*penalty ≤ 0.80*value U := by
    apply (mul_le_mul_of_nonneg_right (sqrt_le_sqrt joint) penalty_nonneg).trans
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 0.59),mul_right_comm]
    exact mul_le_mul scale hU (sqrt_nonneg _) (by norm_num)
  let total := d+productWord R p1+productWord R' p2
  have inside :
      2.55*binaryPower ((diagonalNumerator p t p a₀:ℝ)/8) +
        6.60*sqrt (value rho)*binaryPower ((positiveNumerator p t p a₀:ℝ)/32) +
        27.82*(value rho)^(1/4:ℝ)*binaryPower ((negativeNumerator p t p a₀:ℝ)/32) ≤ value total := by
    unfold total
    rw [plus,plus]
    exact add_le_add (add_le_add hd middle) last

  let g := heightDecay a₀ a
  have gn : 0 ≤ g := (heightDecay_pos a₀ a).le
  obtain ⟨d0,d1,d2⟩ := BrunBudget.height_powers (p:=p) (t:=t) (b:=p) ordered
  have component (c x y : ℝ) (cNonneg : 0 ≤ c) (drop : x ≤ g*y) : c*x ≤ g*(c*y) :=
    (mul_le_mul_of_nonneg_left drop cNonneg).trans_eq (by ring)
  have decay :
      2.55*binaryPower ((diagonalNumerator p t p a:ℝ)/8) +
        6.60*sqrt (value rho)*binaryPower ((positiveNumerator p t p a:ℝ)/32) +
        27.82*(value rho)^(1/4:ℝ)*binaryPower ((negativeNumerator p t p a:ℝ)/32) ≤ g*value total := by
    have first := component 2.55 _ _ (by norm_num) d0
    have second := component (6.60*sqrt (value rho)) _ _ (by positivity) d1
    have third := component (27.82*(value rho)^(1/4:ℝ)) _ _ (by have := nonnegative rho; positivity) d2
    exact (add_le_add (add_le_add first second) third).trans
      (by simpa only [mul_add] using mul_le_mul_of_nonneg_left inside gn)
  have raw := mul_le_mul outer decay (by have := nonnegative rho; unfold binaryPower; positivity)
    (mul_nonneg (by norm_num) (nonnegative U))
  refine vals.trans (raw.trans ?_)
  calc
    _ = g*(0.80*(value U*value total)) := by ring
    _ ≤ g*value (word powers rho normM normB) := by
      apply mul_le_mul_of_nonneg_left _ gn
      exact (mul_le_mul_of_nonneg_left (productWord_sound U total) (by norm_num)).trans
        (by rw [show (0.80:ℝ) = 80/100 by norm_num]
            unfold word
            simpa only [Nat.cast_ofNat, U, total, d, R, R', p1, p2] using
              scaleWord_sound (productWord U total) 80 100 (by decide))

end OppermannP2.WeightedD6Budget

namespace OppermannP2.WeightedBrunBudget

open Finset Real BrunBudget BrunLag BrunRectangle WeightedAxisNorms WeightedBrunLags WeightedBrunFourier

theorem word_sound_height {n A p t j a₀ a : ℕ} (hn : 1999 ≤ n) (ordered : a₀≤a)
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
    {powers : Powers} {pos neg rho sigma : ℕ} (checked : ValidPowers p t j a₀ powers)
    (hp : α ≤ value pos) (hm : β ≤ value neg)
    (joint : ρ*τ ≤ 0.59 * (value rho * value sigma)) :
    |halfTentRectangle n A M B w c|/sqrt ((n:ℝ)^2+2*n) ≤ heightDecay a₀ a*value (word powers pos neg rho sigma) := by
  have shape := quarter_score hn hA hj score M B w c mbox bbox hρ hτ hα hβ
    mlo mhi blo bhi hpos hposBack hneg hnegBack
  let outer := upperRoot (productWord rho sigma * unit)
  let part := rectangleWord powers pos neg
  have regular : sqrt (value rho * value sigma) ≤ value outer :=
    (sqrt_le_sqrt (productWord_sound _ _)).trans (rootWord_sound _)
  have radius : sqrt (0.59:ℝ) ≤ 0.77 := (sqrt_le_left (by norm_num)).mpr (by norm_num)
  have product : sqrt (ρ*τ) ≤ 0.77 * value outer := by
    apply (sqrt_le_sqrt joint).trans
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 0.59)]
    exact mul_le_mul radius regular (sqrt_nonneg _) (by norm_num)

  let g := heightDecay a₀ a
  have gn : 0 ≤ g := (heightDecay_pos a₀ a).le
  have drop := BrunLedger.price_height_decay (i:=p) (r:=t) (b:=j) true ordered α β
  change lengthFactor p j * sqrt (diagonalPart p t j a ^ 2 + positivePart p t j a α ^ 2 +
    negativePart p t j a β ^ 2) ≤ _ at drop
  have geometry := drop.trans (mul_le_mul_of_nonneg_left (rectangleWord_sound checked hp hm) gn)
  refine shape.trans ((mul_le_mul product geometry (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    (by unfold value; positivity)).trans ?_)
  calc
    _ = g*((77/100:ℝ) * (value outer * value part)) := by ring
    _ ≤ g*((77/100:ℝ) * value (markedRectangleWord powers pos neg rho sigma)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (productWord_sound _ _) (by norm_num)) gn
    _ ≤ _ := mul_le_mul_of_nonneg_left (scaleWord_sound _ 77 100 (by decide)) gn

#print axioms WeightedD6Budget.word_sound_height
#print axioms word_sound_height

end OppermannP2.WeightedBrunBudget
