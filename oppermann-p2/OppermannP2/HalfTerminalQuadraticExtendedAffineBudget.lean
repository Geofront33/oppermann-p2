import OppermannP2.HalfTerminalQuadraticCenteredLower
import OppermannP2.HalfTerminalQuadraticFeeEnvelope

/-! Two moment records suffice to budget a family of affine tail prices. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover

open Finset LegendreP2.Elementary
open CompressedTail (rationalPanel)
open private rationalPanel_cast from OppermannP2.HalfTerminalQuadraticFeeEnvelope
open private le_up_mul from LegendreP2.Elementary

private def affineMoments (span : ℕ) (constant slope : SharedMoments) : SharedMoments :=
  ⟨constant.first+span*slope.first, constant.second+span*slope.second,
    constant.third+span*slope.third, constant.fourth+span*slope.fourth,
    constant.variation+span*slope.variation⟩

def affineRaw (count span : ℕ) (constant slope : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i<count then constant i + span*slope i else 0

private theorem affine_moment (base count power span : ℕ) (constant slope : ℕ → ℕ) :
    reciprocalMoment base count power (affineRaw count span constant slope) =
      reciprocalMoment base count power constant+span*reciprocalMoment base count power slope := by
  unfold reciprocalMoment
  rw [mul_sum, ←sum_add_distrib]
  apply sum_congr rfl
  intro i inside
  simp only [affineRaw, ite_eq_left (mem_range.mp inside), Nat.cast_add, Nat.cast_mul]
  ring

private theorem affine_variation (count span : ℕ) (constant slope : ℕ → ℕ) :
    rawVariation (affineRaw count span constant slope) count ≤
      rawVariation constant count+span*rawVariation slope count := by
  unfold rawVariation
  rw [mul_sum, ←sum_add_distrib]
  apply sum_le_sum
  intro i inside
  rw [show affineRaw count span constant slope i = constant i+span*slope i by
    exact ite_eq_left (mem_range.mp inside)]
  have next : affineRaw count span constant slope (i+1) ≤ constant (i+1)+span*slope (i+1) := by
    unfold affineRaw
    split
    · exact le_rfl
    · exact Nat.zero_le _
  have a : constant (i+1) ≤ constant i+(constant (i+1)-constant i) := by omega
  have h := Nat.mul_le_mul_left span
    (show slope (i+1) ≤ slope i+(slope (i+1)-slope i) by omega)
  rw [Nat.mul_add] at h
  omega

private theorem sharpened_le_centered (k current next : ℕ) :
    centeredFeeSharperLower k current next ≤ centeredFee k current next := by
  unfold centeredFeeSharperLower centeredFeeWithLower centeredFee centeredLowerDivisor
  split
  · apply Nat.add_le_add_left
    change ((next-current) ⌈/⌉ 44000) ≤ ((next-current) ⌈/⌉ 12001)
    apply (ceilDiv_le_iff_le_mul (by decide)).mpr
    have lower := le_up_mul (next-current) 12001 (by decide)
    rw [mul_comm] at lower
    exact lower.trans (Nat.mul_le_mul_right _ (by decide))
  · exact le_rfl

/-- A directed cap for the Abel fee when the raw numerator is
`constant + span * slope` and the next fee past its end is zero. -/
def affinePanelCap (initial base count shift height ticks span : ℕ)
    (constant slope : SharedMoments) : ℚ :=
  let m := affineMoments span constant slope
  let C := (ticks:ℚ)/centeredPrecision
  (rationalPanel base count shift m -
      (4999/10000:ℚ)*((base:ℚ)/(base+shift))^2*(m.second/(SharedMoments.scale:ℚ)) +
      ((initial+m.variation:ℕ):ℚ)*C+m.variation/12001)/height +
    (count:ℚ)/base+(count:ℚ)*C+(count:ℚ)/12001+3*count

theorem affine_tail_le {base count shift height ticks span limit : ℕ}
    (constant slope : ℕ → ℕ)
    (nonempty : 0<count) (positive : 0<base) (start : 3334≤base+shift) (trim : 0<height)
    (tick : ∀ j∈range count, centeredUpperTicks (base+shift+j+1)≤ticks)
    {a h : SharedMoments}
    (checkedA : SharedMoments.sumFromAt base constant 0 count=a)
    (checkedH : SharedMoments.sumFromAt base slope 0 count=h)
    (room : affinePanelCap (constant 0+span*slope 0) base count shift height ticks span a h≤limit) :
    (∑ j∈range count, centeredFeeSharperLower (base+shift+j)
      (up (affineRaw count span constant slope j) height)
      (up (affineRaw count span constant slope (j+1)) height)) ≤ limit := by
  let raw := affineRaw count span constant slope
  let m := affineMoments span a h
  obtain ⟨a₁,a₂,a₃,a₄,av⟩ := SharedMoments.soundAt positive checkedA
  obtain ⟨h₁,h₂,h₃,h₄,hv⟩ := SharedMoments.soundAt positive checkedH
  have first : reciprocalMoment base count 1 raw ≤ (m.first:ℝ)/SharedMoments.scale := by
    dsimp [m, affineMoments, raw]
    rw [affine_moment]
    push_cast
    rw [add_div, mul_div_assoc]
    gcongr
  have second : (m.second:ℝ)/SharedMoments.scale ≤ reciprocalMoment base count 2 raw := by
    dsimp [m, affineMoments, raw]
    rw [affine_moment]
    push_cast
    rw [add_div, mul_div_assoc]
    gcongr
  have third : reciprocalMoment base count 3 raw ≤ (m.third:ℝ)/SharedMoments.scale := by
    dsimp [m, affineMoments, raw]
    rw [affine_moment]
    push_cast
    rw [add_div, mul_div_assoc]
    gcongr
  have fourth : (m.fourth:ℝ)/SharedMoments.scale ≤ reciprocalMoment base count 4 raw := by
    dsimp [m, affineMoments, raw]
    rw [affine_moment]
    push_cast
    rw [add_div, mul_div_assoc]
    gcongr
  have variation : rawVariation raw count ≤ m.variation := by
    dsimp [m, affineMoments]
    rw [←av, ←hv]
    exact affine_variation count span constant slope
  have principal := reciprocal_sum_le_moments (d:=shift) raw positive first second third fourth
  rw [←rationalPanel_cast] at principal
  have zero : raw count=0 := by simp [raw, affineRaw]
  have bound := centered_tail_le_of_corrected_principal raw positive start trim zero tick principal second
  apply (sum_le_sum (fun j (_ : j∈range count) => sharpened_le_centered _ _ _)).trans
  apply (Nat.cast_le (α:=ℝ)).mp
  refine bound.trans ?_
  have cap : (affinePanelCap (constant 0+span*slope 0) base count shift height ticks span a h:ℝ) ≤ limit := by
    exact_mod_cast room
  apply le_trans _ cap
  have v : (rawVariation raw count:ℝ) ≤ m.variation := by exact_mod_cast variation
  have firstRaw : raw 0=constant 0+span*slope 0 := ite_eq_left nonempty
  have firstReal : (raw 0:ℝ) = (constant 0:ℝ)+span*slope 0 := by exact_mod_cast firstRaw
  push_cast [affinePanelCap]
  rw [←firstReal]
  gcongr

#print axioms affine_tail_le

end OppermannP2.HalfTerminalQuadratic.ExtendedCover
