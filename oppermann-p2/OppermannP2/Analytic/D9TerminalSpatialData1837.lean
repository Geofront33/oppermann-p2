import OppermannP2.Analytic.D9TerminalSpatialChecks1837A
import OppermannP2.Analytic.D9TerminalSpatialChecks1837B
import OppermannP2.Analytic.D9TerminalSpatialChecks1837C

/-! Checked numeric choices and aggregate spatial words for the first terminal band. -/

namespace OppermannP2.D9TerminalFirst

open Finset Real BrunBudget HighMarkedRosser
open LegendreP2.DyadicPrimeMass (Theta4)
open HalfTable (halfTableVolume)
open BrunMarkedAdapter (sieveSign)
open private nonnegative volume_nonneg from OppermannP2.Analytic.D9TerminalSpatial1837

noncomputable section

set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

attribute [local irreducible] spatialRows spatialLevel spatialWord

theorem spatialRows_valid {i : ℕ} (hi : i∈Ico 185 886) : (spatialRows i).Valid i := by
  obtain ⟨left,right⟩ := mem_Ico.mp hi
  by_cases before0 : i < 249
  · exact checkSpan_sound checked_0 (by omega) (by omega)
  by_cases before1 : i < 313
  · exact checkSpan_sound checked_1 (by omega) (by omega)
  by_cases before2 : i < 377
  · exact checkSpan_sound checked_2 (by omega) (by omega)
  by_cases before3 : i < 441
  · exact checkSpan_sound checked_3 (by omega) (by omega)
  by_cases before4 : i < 505
  · exact checkSpan_sound checked_4 (by omega) (by omega)
  by_cases before5 : i < 569
  · exact checkSpan_sound checked_5 (by omega) (by omega)
  by_cases before6 : i < 633
  · exact checkSpan_sound checked_6 (by omega) (by omega)
  by_cases before7 : i < 697
  · exact checkSpan_sound checked_7 (by omega) (by omega)
  by_cases before8 : i < 761
  · exact checkSpan_sound checked_8 (by omega) (by omega)
  by_cases before9 : i < 825
  · exact checkSpan_sound checked_9 (by omega) (by omega)
  exact checkSpan_sound checked_10 (by omega) (by omega)

private theorem combine_cost {a b c u v : ℕ}
    (left : ∑ i∈Ico a b, spatialWord i = u) (right : ∑ i∈Ico b c, spatialWord i = v)
    (hab : a ≤ b) (hbc : b ≤ c) : ∑ i∈Ico a c, spatialWord i = u+v :=
  (sum_Ico_consecutive spatialWord hab hbc).symm.trans (congrArg₂ Nat.add left right)

theorem spatialWord_total : ∑ i∈Ico 185 886, spatialWord i = 56944130506 := by
  have prefix_1 : ∑ i∈Ico 185 313, spatialWord i = 2091160319 :=
    combine_cost cost_0 cost_1 (by decide) (by decide)
  have prefix_2 : ∑ i∈Ico 185 377, spatialWord i = 4571922338 :=
    combine_cost prefix_1 cost_2 (by decide) (by decide)
  have prefix_3 : ∑ i∈Ico 185 441, spatialWord i = 8994015867 :=
    combine_cost prefix_2 cost_3 (by decide) (by decide)
  have prefix_4 : ∑ i∈Ico 185 505, spatialWord i = 15310492362 :=
    combine_cost prefix_3 cost_4 (by decide) (by decide)
  have prefix_5 : ∑ i∈Ico 185 569, spatialWord i = 20297912600 :=
    combine_cost prefix_4 cost_5 (by decide) (by decide)
  have prefix_6 : ∑ i∈Ico 185 633, spatialWord i = 24915390539 :=
    combine_cost prefix_5 cost_6 (by decide) (by decide)
  have prefix_7 : ∑ i∈Ico 185 697, spatialWord i = 28293087374 :=
    combine_cost prefix_6 cost_7 (by decide) (by decide)
  have prefix_8 : ∑ i∈Ico 185 761, spatialWord i = 32486777912 :=
    combine_cost prefix_7 cost_8 (by decide) (by decide)
  have prefix_9 : ∑ i∈Ico 185 825, spatialWord i = 40026963045 :=
    combine_cost prefix_8 cost_9 (by decide) (by decide)
  exact combine_cost prefix_9 cost_10 (by decide) (by decide)

/-- The exact first terminal spatial bound with its height decay. -/
theorem terminal1837_spatial {n A H : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : 1837 ≤ H)
    (score : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4) :
    (∑ i∈Ico 185 886,
      |halfTentRectangle n A (upperModuli 742 (spatialLevel i)) (primesInBit i) sieveSign (weight 3626)|) ≤ heightDecay 7348 (4*H)*value 56944130506*halfTableVolume n 742 :=
  rectangles_sound theta hn hA height score spatialRows (fun _ hi => spatialRows_valid hi)
    (by simpa only [spatialWord] using spatialWord_total.le)

private theorem height_lt_one {H : ℕ} (height : 1837 ≤ H) : heightDecay 7348 (4*H) ≤ 1 := by
  have h : (1837:ℝ) ≤ H := Nat.cast_le.mpr height
  unfold heightDecay binaryPower
  rw [← Real.rpow_zero (2:ℝ)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith

theorem terminal1837_spatial_early {n A H : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : 1837 ≤ H)
    (score : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4) :
    (∑ i∈Ico 185 886,
      |halfTentRectangle n A (upperModuli 742 (spatialLevel i)) (primesInBit i) sieveSign (weight 3626)|) ≤ value 60000000000*halfTableVolume n 742 := by
  refine (terminal1837_spatial theta hn hA height score).trans ?_
  apply mul_le_mul_of_nonneg_right _ (volume_nonneg n)
  exact (mul_le_mul_of_nonneg_right (height_lt_one height) (nonnegative _)).trans
    (by norm_num [value,unit])

theorem terminal1837_spatial_late {n A H : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : 1849 ≤ H)
    (score : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4) :
    (∑ i∈Ico 185 886,
      |halfTentRectangle n A (upperModuli 742 (spatialLevel i)) (primesInBit i) sieveSign (weight 3626)|) ≤ value 3000000000*halfTableVolume n 742 := by
  have decay : heightDecay 7348 (4*H) ≤ heightDecay 7348 (4*1849) := by
    have h : (1849:ℝ) ≤ H := Nat.cast_le.mpr height
    unfold heightDecay binaryPower
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have power : PowerWord (-3*(((4*1849:ℕ):ℤ)-7348)) 32 388736063997 := by decide +kernel
  have word := decay.trans (heightDecay_word (a₀:=7348) (a:=4*1849) power)
  refine (terminal1837_spatial theta hn hA (by omega : 1837 ≤ H) score).trans ?_
  apply mul_le_mul_of_nonneg_right _ (volume_nonneg n)
  exact (mul_le_mul_of_nonneg_right word (nonnegative _)).trans (by norm_num [value,unit])

#print axioms spatialWord_total
#print axioms terminal1837_spatial_early
#print axioms terminal1837_spatial_late

/-- The height factors needed by the two budgets used for the first band. -/
def heightFactorWord (H : ℕ) : ℕ := if H < 1849 then unit else 388736063997

def spatialAt (H i : ℕ) : ℕ := productWord (heightFactorWord H) (spatialWord i)

private theorem heightFactor_sound {H : ℕ} (height : 1837 ≤ H) :
    heightDecay 7348 (4*H) ≤ value (heightFactorWord H) := by
  unfold heightFactorWord
  split
  · rw [show value unit=1 by norm_num [value,unit]]
    exact height_lt_one height
  next h =>
    have lateNat : (1849:ℕ) ≤ H := Nat.le_of_not_lt h
    have castLate : ((1849:ℕ):ℝ) ≤ (H:ℝ) := Nat.cast_le.mpr lateNat
    have late : (1849:ℝ) ≤ H := by simpa only [Nat.cast_ofNat] using castLate
    have decay : heightDecay 7348 (4*H) ≤ heightDecay 7348 (4*1849) := by
      unfold heightDecay binaryPower
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith
    have power : PowerWord (-3*(((4*1849:ℕ):ℤ)-7348)) 32 388736063997 := by decide +kernel
    exact decay.trans (heightDecay_word (a₀:=7348) (a:=4*1849) power)

/-- Each marked bit now supplies the integer spatial word of the D9 readout. -/
theorem rectangle_word {n A H i : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : 1837 ≤ H)
    (score : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4) (hi : i∈Ico 185 886) :
    |halfTentRectangle n A (upperModuli 742 (spatialLevel i)) (primesInBit i) sieveSign (weight 3626)| ≤ value (spatialAt H i)*halfTableVolume n 742 := by
  have raw := rectangle_sound theta hn hA height score hi (spatialRows_valid hi)
  have base : |halfTentRectangle n A (upperModuli 742 (spatialLevel i)) (primesInBit i) sieveSign (weight 3626)| ≤
      heightDecay 7348 (4*H)*value (spatialWord i)*halfTableVolume n 742 := by
    simpa only [spatialWord] using raw
  refine base.trans ?_
  apply mul_le_mul_of_nonneg_right _ (volume_nonneg n)
  exact (mul_le_mul_of_nonneg_right (heightFactor_sound height) (nonnegative _)).trans
    (productWord_sound _ _)

private theorem productWord_ceil (w x : ℕ) : (productWord w x:ℝ) ≤ (w:ℝ)*x/(unit:ℝ)+1 := by
  have hn : productWord w x * unit ≤ w*x+unit := by
    unfold productWord ceilDiv
    exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le ..)
  have hr : (productWord w x:ℝ) * (unit:ℝ) ≤ (w:ℝ)*x+unit := by exact_mod_cast hn
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<unit)).mpr at hr
  simpa only [add_div,div_self (by norm_num : (unit:ℝ)≠0)] using hr

private theorem productWord_sum_bound (w : ℕ) :
    ((∑ i ∈ Ico 185 886, productWord w (spatialWord i)):ℝ) ≤ (w:ℝ)*56944130506/(unit:ℝ)+701 := by
  push_cast
  calc
    _ ≤ ∑ i ∈ Ico 185 886, ((w:ℝ)*(spatialWord i:ℝ)/(unit:ℝ)+1) :=
      sum_le_sum (fun i _ => productWord_ceil w (spatialWord i))
    _ = _ := by
      rw [sum_add_distrib,←sum_div,←mul_sum,←Nat.cast_sum,spatialWord_total]
      norm_num

theorem spatialAt_total_early {H : ℕ} (height : H<1849) :
    ∑ i ∈ Ico 185 886, spatialAt H i ≤ 60000000000 := by
  have h := (productWord_sum_bound unit).trans (by norm_num [unit] :
    (unit:ℝ)*56944130506/(unit:ℝ)+701 ≤ 60000000000)
  unfold spatialAt heightFactorWord
  simp only [ite_eq_left height]
  exact_mod_cast h

theorem spatialAt_total_late {H : ℕ} (height : 1849 ≤ H) :
    ∑ i ∈ Ico 185 886, spatialAt H i ≤ 3000000000 := by
  have h := (productWord_sum_bound 388736063997).trans (by norm_num [unit] :
    (388736063997:ℝ)*56944130506/(unit:ℝ)+701 ≤ 3000000000)
  unfold spatialAt heightFactorWord
  simp only [ite_eq_right (Nat.not_lt.mpr height)]
  exact_mod_cast h

#print axioms rectangle_word
#print axioms spatialAt_total_early
#print axioms spatialAt_total_late

end
end OppermannP2.D9TerminalFirst
