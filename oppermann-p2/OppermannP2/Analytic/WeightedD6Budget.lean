import OppermannP2.Analytic.WeightedD6Fourier
import OppermannP2.Analytic.BrunBudget

/-! Directed integer bounds for the weighted D6 branch. -/
namespace OppermannP2.WeightedD6Budget

open Finset Real BrunBudget WeightedAxisNorms WeightedD6Mode

noncomputable section

private theorem natPower (t : ℕ) : ((2^t:ℕ):ℝ) = binaryPower t := by
  simp [binaryPower,rpow_natCast]
private theorem times (x y : ℝ) : binaryPower x * binaryPower y = binaryPower (x+y) :=
  (rpow_add (by norm_num) x y).symm
private theorem ratio (x y : ℝ) : binaryPower x / binaryPower y = binaryPower (x-y) :=
  (rpow_sub (by norm_num) x y).symm
private theorem binaryRpow (x y : ℝ) : (binaryPower x)^y = binaryPower (x*y) := by
  unfold binaryPower
  rw [rpow_mul (by norm_num : (0:ℝ)≤2)]
private theorem binarySqrt (x : ℝ) : sqrt (binaryPower x) = binaryPower (x/2) := by
  rw [sqrt_eq_rpow,binaryRpow]
  congr 1
  ring

private theorem lower_root {n a : ℕ} (score : (2:ℕ)^a ≤ (n^2+2*n)^4) :
    binaryPower ((a:ℝ)/8) ≤ sqrt ((n:ℝ)^2+2*n) := by
  have s : (2:ℝ)^a ≤ ((n:ℝ)^2+2*n)^4 := by exact_mod_cast score
  have v := rpow_le_rpow (by positivity) s (by norm_num : (0:ℝ)≤1/8)
  rw [←rpow_natCast (2:ℝ) a,←rpow_natCast ((n:ℝ)^2+2*n) 4,
    ←rpow_mul (by norm_num : (0:ℝ)≤2),←rpow_mul (by positivity : (0:ℝ)≤(n:ℝ)^2+2*n)] at v
  norm_num at v
  rw [sqrt_eq_rpow]
  simpa [binaryPower,div_eq_mul_inv] using v

/-- The D6 rectangle after normalization at an arbitrary certified quarter score. -/
theorem normalized {n A p t a : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico (2^t) (2*2^t)) (bbox : B ⊆ Ico (2^p) (2*2^p))
    {rho tau eta : ℝ} (hrho : 0 ≤ rho) (htau : 0 ≤ tau) (heta : 0 ≤ eta)
    (mlo : (∑ m ∈ M, lowSq ((2^t:ℕ):ℝ) m*(w m)^2) ≤ tau*((2^t:ℕ):ℝ))
    (mhi : (∑ m ∈ M, highSq ((2^t:ℕ):ℝ) m*(w m)^2) ≤ tau*((2^t:ℕ):ℝ))
    (blo : (∑ d ∈ B, lowSq ((2^p:ℕ):ℝ) d*(c d)^2) ≤ eta*((2^p:ℕ):ℝ))
    (bhi : (∑ d ∈ B, highSq ((2^p:ℕ):ℝ) d*(c d)^2) ≤ eta*((2^p:ℕ):ℝ))
    (bcount : (B.card:ℝ) ≤ rho*((2^p:ℕ):ℝ)) :
    let S := sqrt ((n:ℝ)^2+2*n)
    |halfTentRectangle n A M B w c|/S ≤ (sqrt (eta*tau)*penalty)*(
      2.55*binaryPower ((diagonalNumerator p t p a:ℝ)/8) +
      6.60*sqrt rho*binaryPower ((positiveNumerator p t p a:ℝ)/32) +
      27.82*rho^(1/4:ℝ)*binaryPower ((negativeNumerator p t p a:ℝ)/32)) := by
  let S := sqrt ((n:ℝ)^2+2*n)
  let U := binaryPower ((a:ℝ)/8)
  let T : ℝ := ((2^t:ℕ):ℝ)
  let P : ℝ := ((2^p:ℕ):ℝ)
  have bound := WeightedD6Fourier.bound hn hA (by positivity : 0<(2:ℕ)^t) (by positivity : 0<(2:ℕ)^p)
    M B w c mbox bbox hrho htau heta mlo mhi blo bhi bcount
  have up : 0 < U := binaryPower_pos _
  have US : U ≤ S := lower_root score
  have sp : 0 < S := up.trans_le US
  have pp : 0 ≤ P := by dsimp [P]; positivity
  have tp : 0 ≤ T := by dsimp [T]; positivity
  have root : sqrt (sqrt S) = S^(1/4:ℝ) := by
    rw [sqrt_eq_rpow,sqrt_eq_rpow,←rpow_mul sp.le]
    norm_num
  have quotient : S^(1/4:ℝ)/S = (S^(3/4:ℝ))⁻¹ := by
    conv_lhs => enter [2]; rw [←rpow_one S]
    rw [←rpow_sub sp,show (1/4:ℝ)-1 = -(3/4) by norm_num,rpow_neg sp.le]
  have product : S^(1/4:ℝ)*S = S^(5/4:ℝ) := by
    conv_lhs => enter [2]; rw [←rpow_one S]
    rw [←rpow_add sp,show (1/4:ℝ)+1=5/4 by norm_num]
  have d0 : (2.55*P*T/sqrt P)/S ≤ 2.55*binaryPower ((diagonalNumerator p t p a:ℝ)/8) := by
    apply (div_le_div_of_nonneg_left (by positivity) up US).trans_eq
    rw [show (2.55*P*T/sqrt P)/U = 2.55*((P*T/sqrt P)/U) by ring]
    dsimp only [P,T,U]
    simp only [natPower,binarySqrt,times,ratio]
    congr 1
    unfold diagonalNumerator
    push_cast
    ring
  have d1 : (6.60*sqrt rho*P*sqrt T*sqrt (sqrt S))/S ≤
      6.60*sqrt rho*binaryPower ((positiveNumerator p t p a:ℝ)/32) := by
    rw [root,mul_div_assoc,quotient,←div_eq_mul_inv]
    have m := rpow_le_rpow up.le US (by norm_num : (0:ℝ)≤3/4)
    apply (div_le_div_of_nonneg_left (by positivity) (rpow_pos_of_pos up _) m).trans_eq
    rw [show (6.60*sqrt rho*P*sqrt T)/U^(3/4:ℝ) =
      6.60*sqrt rho*((P*sqrt T)/U^(3/4:ℝ)) by ring]
    dsimp only [P,T,U]
    simp only [natPower,binarySqrt,binaryRpow,times,ratio]
    congr 1
    unfold positiveNumerator
    push_cast
    ring
  have d2 : (27.82*rho^(1/4:ℝ)*P*T/sqrt (sqrt S))/S ≤
      27.82*rho^(1/4:ℝ)*binaryPower ((negativeNumerator p t p a:ℝ)/32) := by
    rw [root,div_div,product]
    have m := rpow_le_rpow up.le US (by norm_num : (0:ℝ)≤5/4)
    apply (div_le_div_of_nonneg_left (by positivity) (rpow_pos_of_pos up _) m).trans_eq
    rw [show (27.82*rho^(1/4:ℝ)*P*T)/U^(5/4:ℝ) =
      27.82*rho^(1/4:ℝ)*((P*T)/U^(5/4:ℝ)) by ring]
    dsimp only [P,T,U]
    simp only [natPower,binaryRpow,times,ratio]
    congr 1
    unfold negativeNumerator
    push_cast
    ring
  apply (div_le_div_of_nonneg_right bound sp.le).trans
  rw [mul_div_assoc,add_div,add_div]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add d0 d1) d2) (mul_nonneg (sqrt_nonneg _) penalty_nonneg)

private theorem nonnegative (w : ℕ) : 0 ≤ value w := by unfold value; positivity
private theorem plus (w v : ℕ) : value (w+v) = value w + value v := by simp [value,add_div]

/-- Fixed-point D6 price using the ordinary support cardinalities. -/
def word (powers : Powers) (density normM normB : ℕ) : ℕ :=
  let outer := upperRoot (productWord normM normB * unit)
  let factor := upperRoot (density*unit)
  scaleWord (productWord outer (scaleWord powers.diagonal 255 100 +
    productWord factor (scaleWord powers.positive 66 10) +
    productWord (upperRoot (factor*unit)) (scaleWord powers.negative 2782 100))) 80 100

/-- Usable D6 word for a real rectangle, with certified powers and density words. -/
theorem word_sound {n A p t a : ℕ} (hn : 1999 ≤ n)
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
    {powers : Powers} (checked : ValidPowers p t p a powers) :
    |halfTentRectangle n A M B w c|/sqrt ((n:ℝ)^2+2*n) ≤ value (word powers rho normM normB) := by
  let d := scaleWord powers.diagonal 255 100
  let p1 := scaleWord powers.positive 66 10
  let p2 := scaleWord powers.negative 2782 100
  let R := upperRoot (rho*unit)
  let R' := upperRoot (R*unit)
  let U := upperRoot (productWord normM normB*unit)
  have hd : 2.55*binaryPower ((diagonalNumerator p t p a:ℝ)/8) ≤ value d :=
    (mul_le_mul_of_nonneg_left (powerWord_sound (by decide) checked.1) (by norm_num)).trans
      (by
        rw [show (2.55:ℝ)=255/100 by norm_num]
        exact scaleWord_sound powers.diagonal 255 100 (by decide))
  have hp1 : 6.60*binaryPower ((positiveNumerator p t p a:ℝ)/32) ≤ value p1 :=
    (mul_le_mul_of_nonneg_left (powerWord_sound (by decide) checked.2.1) (by norm_num)).trans
      (by
        rw [show (6.60:ℝ)=66/10 by norm_num]
        exact scaleWord_sound powers.positive 66 10 (by decide))
  have hp2 : 27.82*binaryPower ((negativeNumerator p t p a:ℝ)/32) ≤ value p2 :=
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
  have middle : 6.60*sqrt (value rho)*binaryPower ((positiveNumerator p t p a:ℝ)/32) ≤
      value (productWord R p1) := by
    rw [mul_assoc,mul_left_comm (6.60:ℝ)]
    exact (mul_le_mul hr hp1 (by unfold binaryPower; positivity) (nonnegative _)).trans (productWord_sound _ _)
  have last : 27.82*(value rho)^(1/4:ℝ)*binaryPower ((negativeNumerator p t p a:ℝ)/32) ≤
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
      2.55*binaryPower ((diagonalNumerator p t p a:ℝ)/8) +
        6.60*sqrt (value rho)*binaryPower ((positiveNumerator p t p a:ℝ)/32) +
        27.82*(value rho)^(1/4:ℝ)*binaryPower ((negativeNumerator p t p a:ℝ)/32) ≤ value total := by
    unfold total
    rw [plus,plus]
    exact add_le_add (add_le_add hd middle) last
  have raw := (mul_le_mul outer inside (by have := nonnegative rho; unfold binaryPower; positivity)
    (by unfold value; positivity))
  refine vals.trans (raw.trans ?_)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (productWord_sound U total) (by norm_num)).trans
    (by rw [show (0.80:ℝ) = 80/100 by norm_num]
        unfold word
        simpa only [Nat.cast_ofNat, U, total, d, R, p1, R', p2] using
          scaleWord_sound (productWord U total) 80 100 (by decide))

end
end OppermannP2.WeightedD6Budget
