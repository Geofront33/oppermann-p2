import OppermannP2.Analytic.AdaptivePairD6Rectangle
import OppermannP2.Analytic.BrunD6Budget

/-! Quarter-score and rounding adapter for the separate D6 price factors. -/

namespace OppermannP2.AdaptivePairD6Normalize

open Real Finset BrunBudget
open private natPower times ratio binaryRpow binarySqrt lower_root
  from OppermannP2.Analytic.BrunD6Budget

noncomputable section

/-- Normalize the three D6 modes at an arbitrary quarter score. -/
theorem spatial {n a p t : ℕ} (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    {x d b c : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (raw :
      let S := sqrt ((n:ℝ)^2+2*n)
      let P : ℝ := (2:ℝ)^p
      let T : ℝ := (2:ℝ)^t
      x ≤ d*(P*T/sqrt P)+b*(P*sqrt T*sqrt (sqrt S))+c*(P*T/sqrt (sqrt S))) :
    x/sqrt ((n:ℝ)^2+2*n) ≤
      d*binaryPower ((diagonalNumerator p t p a:ℝ)/8) +
      b*binaryPower ((positiveNumerator p t p a:ℝ)/32) +
      c*binaryPower ((negativeNumerator p t p a:ℝ)/32) := by
  let S := sqrt ((n:ℝ)^2+2*n)
  let U := binaryPower ((a:ℝ)/8)
  let T : ℝ := ((2^t:ℕ):ℝ)
  let P : ℝ := ((2^p:ℕ):ℝ)
  have up : 0 < U := binaryPower_pos _
  have US : U ≤ S := lower_root score
  have sp : 0 < S := up.trans_le US
  have pp : 0 ≤ P := by dsimp [P]; positivity
  have tp : 0 ≤ T := by dsimp [T]; positivity
  have fixed : sqrt (sqrt S) = S^(1/4:ℝ) := by
    rw [sqrt_eq_rpow,sqrt_eq_rpow,←rpow_mul sp.le]
    norm_num
  have quotient : S^(1/4:ℝ)/S = (S^(3/4:ℝ))⁻¹ := by
    conv_lhs => enter [2]; rw [←rpow_one S]
    rw [←rpow_sub sp,show (1/4:ℝ)-1 = -(3/4) by norm_num,rpow_neg sp.le]
  have product : S^(1/4:ℝ)*S = S^(5/4:ℝ) := by
    conv_lhs => enter [2]; rw [←rpow_one S]
    rw [←rpow_add sp,show (1/4:ℝ)+1=5/4 by norm_num]
  have d0 : (P*T/sqrt P)/S ≤ binaryPower ((diagonalNumerator p t p a:ℝ)/8) := by
    apply (div_le_div_of_nonneg_left (by positivity) up US).trans_eq
    dsimp only [P,T,U]
    simp only [natPower,binarySqrt,times,ratio]
    congr 1
    unfold diagonalNumerator
    push_cast
    ring
  have d1 : (P*sqrt T*sqrt (sqrt S))/S ≤ binaryPower ((positiveNumerator p t p a:ℝ)/32) := by
    rw [fixed,mul_div_assoc,quotient,←div_eq_mul_inv]
    have m := rpow_le_rpow up.le US (by norm_num : (0:ℝ)≤3/4)
    apply (div_le_div_of_nonneg_left (by positivity) (rpow_pos_of_pos up _) m).trans_eq
    dsimp only [P,T,U]
    simp only [natPower,binarySqrt,binaryRpow,times,
      ratio]
    congr 1
    unfold positiveNumerator
    push_cast
    ring
  have d2 : (P*T/sqrt (sqrt S))/S ≤ binaryPower ((negativeNumerator p t p a:ℝ)/32) := by
    rw [fixed,div_div,product]
    have m := rpow_le_rpow up.le US (by norm_num : (0:ℝ)≤5/4)
    apply (div_le_div_of_nonneg_left (by positivity) (rpow_pos_of_pos up _) m).trans_eq
    dsimp only [P,T,U]
    simp only [natPower,binaryRpow,times,ratio]
    congr 1
    unfold negativeNumerator
    push_cast
    ring
  have cost : x ≤ d*(P*T/sqrt P)+b*(P*sqrt T*sqrt (sqrt S))+c*(P*T/sqrt (sqrt S)) := by
    simpa only [P,T,S,Nat.cast_pow,Nat.cast_ofNat] using raw
  calc
    _ ≤ (d*(P*T/sqrt P)+b*(P*sqrt T*sqrt (sqrt S))+c*(P*T/sqrt (sqrt S)))/S :=
      div_le_div_of_nonneg_right cost sp.le
    _ = d*((P*T/sqrt P)/S)+b*((P*sqrt T*sqrt (sqrt S))/S)+c*((P*T/sqrt (sqrt S))/S) := by ring
    _ ≤ _ := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left d0 hd) (mul_le_mul_of_nonneg_left d1 hb))
      (mul_le_mul_of_nonneg_left d2 hc)

end

end OppermannP2.AdaptivePairD6Normalize
