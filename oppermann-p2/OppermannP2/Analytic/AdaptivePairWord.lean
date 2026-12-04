import OppermannP2.Analytic.AdaptiveWords
import OppermannP2.HalfTableD9
import OppermannP2.Analytic.AdaptiveWindow

/-! Directed arithmetic for the analytic pair-refund model. The model
uses the remainder after the relative harmonic loss and rectangle debit. -/

namespace OppermannP2.AdaptivePairWord

open Finset LegendreP2
open HalfTable (scale quarterPrefix halfTableVolume)
open DyadicPrimeMass (boundary)
open BlockSieve (V V_pos)
open AdaptiveWords (profileValue)

def massWord (harmonic error : ℕ) : ℕ := harmonic*(scale-error)/scale

def refundWord (harmonic error spatial gap : ℕ) : ℕ :=
  (massWord harmonic error-spatial)*gap/955

private theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]

private theorem value_eq (w : ℕ) : profileValue w = (w:ℝ)/scale := by
  norm_num [profileValue, scale]

theorem massWord_sound {h e : ℕ} (fit : e ≤ scale) :
    profileValue (massWord h e) ≤ profileValue h * (1-profileValue e) := by
  have floor : (massWord h e:ℝ) ≤ ((h:ℝ)*((scale-e:ℕ):ℝ))/(scale:ℝ) := by
    apply (le_div_iff₀ scale_pos).mpr
    have bound : massWord h e * scale ≤ h*(scale-e) := Nat.div_mul_le_self _ _
    exact_mod_cast bound
  calc
    _ ≤ (((h:ℝ)*((scale-e:ℕ):ℝ))/(scale:ℝ))/(scale:ℝ) := by
      simpa only [value_eq] using div_le_div_of_nonneg_right floor scale_pos.le
    _ = _ := by
      rw [Nat.cast_sub fit, value_eq, value_eq]
      field_simp [scale_pos.ne']

/-- The two floors and the saturating subtraction only lower the refund. -/
theorem refundWord_sound {h e s g : ℕ} (fit : e ≤ scale) :
    profileValue (refundWord h e s g)*955 ≤
      max 0 ((profileValue h*(1-profileValue e)-profileValue s)*(g:ℝ)) := by
  by_cases live : s ≤ massWord h e
  · have floor : (refundWord h e s g:ℝ)*955 ≤ ((massWord h e-s:ℕ):ℝ)*(g:ℝ) := by
      have bound : refundWord h e s g * 955 ≤ (massWord h e-s)*g := Nat.div_mul_le_self _ _
      exact_mod_cast bound
    calc
      _ = ((refundWord h e s g:ℝ)*955)/(scale:ℝ) := by rw [value_eq]; ring
      _ ≤ (((massWord h e-s:ℕ):ℝ)*(g:ℝ))/(scale:ℝ) := div_le_div_of_nonneg_right floor scale_pos.le
      _ = (profileValue (massWord h e)-profileValue s)*(g:ℝ) := by
        rw [value_eq, value_eq, Nat.cast_sub live]
        ring
      _ ≤ (profileValue h*(1-profileValue e)-profileValue s)*(g:ℝ) :=
        mul_le_mul_of_nonneg_right (sub_le_sub_right (massWord_sound fit) _) (Nat.cast_nonneg _)
      _ ≤ _ := le_max_right _ _
  · have zero : refundWord h e s g = 0 := by
      simp only [refundWord, Nat.sub_eq_zero_of_le (le_of_not_ge live), zero_mul, Nat.zero_div]
    rw [zero, value_eq, Nat.cast_zero, zero_div, zero_mul]
    exact le_max_left _ _

private theorem scale_rect (n A : ℕ) (P D : Finset ℕ) (g : ℝ) :
    halfTentRectangle n A P D (fun _ => g) AdaptiveWindow.sign =
      g * halfTentRectangle n A P D (fun _ => 1) AdaptiveWindow.sign := by
  simp only [halfTentRectangle, mul_sum, one_mul, mul_assoc]

set_option maxHeartbeats 1500000 in
/-- With the correct lower row and reciprocal main term, the rectangle
interval supplies an actual refund on the corresponding pair family. -/
theorem credit_of_bounds {n A cut level h e s gap : ℕ} (R : Finset (ℕ×ℕ))
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (ordered : ∀ r ∈ R, r.1.Prime ∧ r.2.Prime ∧ r.1 < r.2)
    (past : ∀ r ∈ R, (r.1:ℝ) < boundary cut)
    (credit : ∀ r ∈ R, (gap:ℝ) ≤ max 0 (1957-955-(SievePointwise.score r.1+SievePointwise.score r.2)))
    (brackets : AdaptiveSupport.Brackets (quarterPrefix cut) rows)
    (relative : AdaptiveBracket.direction false *
      (AdaptiveSupport.harmonic (rows false level) - V (quarterPrefix cut)) ≤
      V (quarterPrefix cut) * profileValue e) (eFit : e ≤ scale)
    (harmonic : profileValue h * halfTableVolume n 190 ≤
      (halfRadius n:ℝ) * (∑ d ∈ R.image (fun r => (r.1*r.2:ℕ)), (d:ℝ)⁻¹) * V (quarterPrefix cut))
    (spatial : |halfTentRectangle n A (R.image (fun r => (r.1*r.2:ℕ)))
      (AdaptiveWindow.moduli (rows false level)) (fun _ => 1) AdaptiveWindow.sign| ≤
      profileValue s * halfTableVolume n 190) :
    (refundWord h e s gap:ℝ) *955*halfTableVolume n 190 ≤
      (scale:ℝ) * ∑ r ∈ R, SieveMass.pairRefundMass n A 1957 955 r := by
  let P : Finset ℕ := R.image (fun r => r.1*r.2)
  let D := AdaptiveWindow.moduli (rows false level)
  let W := halfTableVolume n 190
  let M := (halfRadius n:ℝ) * (∑ d ∈ P, (d:ℝ)⁻¹) * V (quarterPrefix cut)
  let E := |halfTentRectangle n A P D (fun _ => 1) AdaptiveWindow.sign|
  have nonnegGap : 0 ≤ (gap:ℝ) := Nat.cast_nonneg _
  have nonnegW : 0 ≤ W := by
    unfold W halfTableVolume
    exact mul_nonneg (Nat.cast_nonneg _)
      (V_pos (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)).le
  have eBound : 0 ≤ 1-profileValue e := sub_nonneg.mpr (by
    rw [value_eq]
    exact (div_le_one scale_pos).mpr (Nat.cast_le.mpr eFit))
  have weightSum : (∑ d ∈ P, (gap:ℝ)/d) = (gap:ℝ)*(∑ d ∈ P, (d:ℝ)⁻¹) := by
    simp only [div_eq_mul_inv, mul_sum]
  have replay := AdaptiveWindow.refund_lower (z := boundary cut) (e := profileValue e)
    (J := 1957) (Y := 955) n A level R (fun _ => (gap:ℝ)) ordered past
    (fun r hr => ⟨nonnegGap, credit r hr⟩) brackets relative
  change (halfRadius n:ℝ)*(∑ d ∈ P, (gap:ℝ)/d)*V (quarterPrefix cut)*(1-profileValue e) -
      |halfTentRectangle n A P D (fun _ => (gap:ℝ)) AdaptiveWindow.sign| ≤ _ at replay
  rw [weightSum, scale_rect, abs_mul, abs_of_nonneg nonnegGap] at replay
  have realLower : (M*(1-profileValue e)-E)*(gap:ℝ) ≤
      ∑ r ∈ R, SieveMass.pairRefundMass n A 1957 955 r := by
    convert replay using 1
    unfold M E
    ring
  have less : ((profileValue h*(1-profileValue e)-profileValue s)*(gap:ℝ))*W ≤
      ∑ r ∈ R, SieveMass.pairRefundMass n A 1957 955 r := by
    have compared : (profileValue h*W*(1-profileValue e)-profileValue s*W)*(gap:ℝ) ≤
        ∑ r ∈ R, SieveMass.pairRefundMass n A 1957 955 r :=
      (mul_le_mul_of_nonneg_right
        (sub_le_sub (mul_le_mul_of_nonneg_right harmonic eBound) spatial) nonnegGap).trans realLower
    convert compared using 1
    ring
  have nonnegRefund : 0 ≤ ∑ r ∈ R, SieveMass.pairRefundMass n A 1957 955 r :=
    sum_nonneg (fun r _ => mul_nonneg (le_max_left _ _) (SieveMass.cofactorMass_nonneg ..))
  have numbered := mul_le_mul_of_nonneg_right (refundWord_sound (h := h) (s := s) (g := gap) eFit) nonnegW
  rw [max_mul_of_nonneg _ _ nonnegW, zero_mul] at numbered
  have total := mul_le_mul_of_nonneg_left (numbered.trans (max_le nonnegRefund less)) scale_pos.le
  convert total using 1
  rw [value_eq]
  field_simp [scale_pos.ne']
  rfl

end OppermannP2.AdaptivePairWord
