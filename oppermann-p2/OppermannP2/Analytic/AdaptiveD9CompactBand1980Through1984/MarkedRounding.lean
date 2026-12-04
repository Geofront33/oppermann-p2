import OppermannP2.Analytic.AdaptiveD9BandColumnSlack
import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.MarkedChord
import OppermannP2.Analytic.AdaptiveD9CompactBand1980Through1984.AnalyticRectangleCount

/-! A single rounding budget for the shared analytic marks. -/

namespace OppermannP2.AdaptiveD9CompactBand1980Through1984

open Finset BrunBudget
open VariableD9MarkerBanks (cell)
open AdaptiveD9VariableMarked (normWord)
open AdaptiveD9CompactRows.MarkersAt193 (markerBank)
open AdaptiveD9CompactMarkerBank.AtCutoff (relativeWord)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem markedSlack_bound {Y : ℝ} (fit : 880 ≤ Y) : markedSlack Y ≤ Y*17082948 := by
  let count := fun i => ((columns i).map fun c => c.modulusEnd-c.early).getD 0
  have yp : 0 ≤ Y := by linarith only [fit]
  have norm : (normWord 193:ℝ)/unit≤120 := by
    apply (div_le_iff₀ (by positivity)).mpr
    norm_num [normWord,fractionWord,ceilDiv,unit]
  have each (i : ℕ) (hi : i∈Icc 48 220) :
      (match columns i with
       | none => 0
       | some col => columnSlack packedPower 193 i (relativeWord markerBank col.level) col Y) ≤
        Y*(2280*(count i:ℝ)+4356) := by
    obtain ⟨lo,high⟩ := mem_Icc.mp hi
    obtain ⟨col,found⟩ := analytic_column i lo high
    rw [found]
    have guard : ((max 193 (4*i):ℕ):ℝ) ≤ Y := by
      apply le_trans _ fit
      have cap : max 193 (4*i)≤880 := max_le (by decide) (Nat.mul_le_mul_left 4 high)
      exact_mod_cast cap
    have decent := analytic_checked lo high found
    have density (r : ℕ) (hr : r∈range col.modulusEnd) : (cell col r).density ≤ unit :=
      analytic_density_cap lo high found ⟨r,mem_range.mp hr⟩
    have shape : ∀ r∈range col.modulusEnd, AdaptiveD9RepricedCells.Valid 1980 i r (cell col r).method := by
      intro r hr
      exact (decent.2.2.2 ⟨r,mem_range.mp hr⟩).2.1
    have cap : (col.modulusEnd:ℝ)≤256 := by exact_mod_cast analytic_column_size lo high found
    have budget := columnSlack_tight (power:=packedPower) compact_packedPower_least
      (Z:=193) (a:=1980) (i:=i) (error:=relativeWord markerBank col.level)
      (by omega) col density shape (N:=120) (E:=4097) (Y:=Y) (by norm_num) norm (analytic_relative_cap col.level) guard
    apply budget.trans
    apply mul_le_mul_of_nonneg_left _ yp
    simp only [count,found,Option.map_some,Option.getD_some]
    linarith only [cap]
  have total : (∑ i ∈ Icc 48 220, (count i:ℝ))≤7162 := by
    rw [←Nat.cast_sum]
    exact_mod_cast analytic_marker_rectangles
  have arithmetic : (∑ i∈Icc 48 220, (2280*(count i:ℝ)+4356))≤17082948 := by
    rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
    rw [show (Icc 48 220).card=173 by decide]
    change 2280*(∑ i ∈ Icc 48 220, (count i:ℝ))+(173:ℝ)*4356≤17082948
    calc
      _ ≤ 2280*(7162:ℝ)+(173:ℝ)*4356 := add_le_add_left
        (mul_le_mul_of_nonneg_left total (by norm_num)) _
      _ = _ := by norm_num
  unfold markedSlack
  apply (sum_le_sum each).trans
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left arithmetic yp

#print axioms markedSlack_bound

end OppermannP2.AdaptiveD9CompactBand1980Through1984
