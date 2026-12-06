import OppermannP2.Analytic.HeadTail.ScoreSieveFrequencyRectangleExperiment

/-! A single ceiling cutoff gives a scale-free price for the crossed
and folded boxes. A separate empty-low-band formula is available where
the extra small-Q power is useful. -/

namespace OppermannP2.ScoreSieveFrequencyCutoffExperiment

open Finset Real
open ScoreSieveFrequencyRectangleExperiment

noncomputable section

def fee (s : ℝ) : ℝ := 2*(5:ℝ)^s + (128/π^2)*(5:ℝ)^(s-2)/(1-(2:ℝ)^(s-2))

def emptyLowFee (s : ℝ) : ℝ := (128/π^2)/(1-(2:ℝ)^(s-2))

private theorem frequencyGap {s : ℝ} (h : s < 2) : 0 < 1-(2:ℝ)^(s-2) := by
  have le := rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) (show s-2<0 by linarith)
  simpa only [rpow_zero,sub_pos] using le

theorem cutoff_fee {Q r : ℝ} (qp : 0 < Q) (rp : 0 ≤ r) (P : Finset ℝ) (A : ℝ→ℝ)
    (A0 : ∀ s∈P,0≤A s) (rates : ∀ s∈P,0<s ∧ s<2) :
    let H := ⌈5*Q⌉₊
    2*r*frequencyPrice P A (H-1:ℕ) + (128*r/π^2)*
      (∑ s∈P, A s*(Q^2*(H:ℝ)^s/(H:ℝ)^2)/(1-(2:ℝ)^(s-2))) ≤
      r*∑ s∈P, A s*Q^s*fee s := by
  intro H
  have hp : 0<H := Nat.ceil_pos.mpr (by positivity)
  have hLo : ((H-1:ℕ):ℝ) ≤ 5*Q :=
    (Nat.lt_ceil.mp (Nat.sub_lt hp (by decide))).le
  have hHi : 5*Q ≤ H := Nat.le_ceil _
  have hr : (0:ℝ)<H := by exact_mod_cast hp
  unfold frequencyPrice
  simp only [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro s hs
  obtain ⟨s0,s2⟩ := rates s hs
  have gap := frequencyGap s2
  have v1 : (((H-1:ℕ):ℝ))^s ≤ (5*Q)^s := rpow_le_rpow (by positivity) hLo s0.le
  have v2 : (H:ℝ)^s/(H:ℝ)^2 ≤ (5*Q)^(s-2) := by
    rw [←rpow_two,←rpow_sub hr]
    exact rpow_le_rpow_of_nonpos (by positivity) hHi (by linarith)
  have ww : 0 ≤ (128*r/π^2)*A s*Q^2/(1-(2:ℝ)^(s-2)) := by positivity [A0 s hs]
  have w1 := mul_le_mul_of_nonneg_left v1 (by positivity [A0 s hs] : 0≤2*r*A s)
  have w2 := mul_le_mul_of_nonneg_left v2 ww
  calc
    _ = (2*r*A s)*((H-1:ℕ):ℝ)^s + ((128*r/π^2)*A s*Q^2/(1-(2:ℝ)^(s-2)))*((H:ℝ)^s/(H:ℝ)^2) := by ring
    _ ≤ (2*r*A s)*(5*Q)^s + ((128*r/π^2)*A s*Q^2/(1-(2:ℝ)^(s-2)))*(5*Q)^(s-2) := add_le_add w1 w2
    _ = _ := by
      rw [mul_rpow (by norm_num : (0:ℝ)≤5) qp.le,mul_rpow (by norm_num : (0:ℝ)≤5) qp.le,rpow_sub qp,rpow_two]
      unfold fee
      field_simp [qp.ne']

theorem empty_low_fee {Q r : ℝ} (P : Finset ℝ) (A : ℝ→ℝ) (rates : ∀ s∈P,0<s) :
    2*r*frequencyPrice P A 0+(128*r/π^2)*(∑ s∈P, A s*(Q^2*(1:ℝ)^s/(1:ℝ)^2)/(1-(2:ℝ)^(s-2))) =
      r*∑ s∈P, A s*Q^2*emptyLowFee s := by
  have zero : frequencyPrice P A 0=0 := by
    unfold frequencyPrice
    exact sum_eq_zero fun s hs=> by rw [zero_rpow (ne_of_gt (rates s hs)),mul_zero]
  rw [zero,mul_zero,zero_add,mul_sum,mul_sum]
  apply sum_congr rfl
  intro s hs
  unfold emptyLowFee
  simp only [one_rpow,one_pow,div_one,mul_one]
  ring

#print axioms cutoff_fee
#print axioms empty_low_fee

end
end OppermannP2.ScoreSieveFrequencyCutoffExperiment
