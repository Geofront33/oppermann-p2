import OppermannP2.Analytic.AdaptiveD9BandColumnSlack
import OppermannP2.Analytic.AdaptiveD9CompactBand2096Through2110.MarkedChord
import OppermannP2.Analytic.AdaptiveD9CompactBand2096Through2110.AnalyticRectangleCount

/-! A single rounding budget for the shared analytic marks. -/

namespace OppermannP2.AdaptiveD9CompactBand2096Through2110

open Finset BrunBudget
open VariableD9MarkerBanks (cell)
open AdaptiveD9VariableMarked (normWord)
open AdaptiveD9CompactRows.MarkersAt204 (markerBank)
open AdaptiveD9CompactMarkerBank.AtCutoff (relativeWord)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem markedSlack_bound {Y : ℝ} (fit : 936 ≤ Y) : markedSlack Y ≤ Y*26258654 := by
  let count := fun i => ((columns i).map fun c => c.modulusEnd-c.early).getD 0
  have yp : 0 ≤ Y := by linarith only [fit]
  have norm : (normWord 204:ℝ)/unit≤127 := by
    apply (div_le_iff₀ (by positivity)).mpr
    norm_num [normWord,fractionWord,ceilDiv,unit]
  have each (i : ℕ) (hi : i∈Icc 51 234) :
      (match columns i with
       | none => 0
       | some col => columnSlack packedPower 204 i (relativeWord markerBank col.level) col Y) ≤
        Y*(2413*(count i:ℝ)+4356) := by
    obtain ⟨lo,high⟩ := mem_Icc.mp hi
    obtain ⟨col,found⟩ := analytic_column i lo high
    rw [found]
    have guard : ((max 204 (4*i):ℕ):ℝ) ≤ Y := by
      apply le_trans _ fit
      have cap : max 204 (4*i)≤936 := max_le (by decide) (Nat.mul_le_mul_left 4 high)
      exact_mod_cast cap
    have decent := analytic_checked lo high found
    have density (r : ℕ) (hr : r∈range col.modulusEnd) : (cell col r).density ≤ unit :=
      analytic_density_cap lo high found ⟨r,mem_range.mp hr⟩
    have shape : ∀ r∈range col.modulusEnd, AdaptiveD9RepricedCells.Valid 2096 i r (cell col r).method := by
      intro r hr
      exact (decent.2.2.2 ⟨r,mem_range.mp hr⟩).2.1
    have cap : (col.modulusEnd:ℝ)≤256 := by exact_mod_cast analytic_column_size lo high found
    have budget := columnSlack_tight (power:=packedPower) compact_packedPower_least
      (Z:=204) (a:=2096) (i:=i) (error:=relativeWord markerBank col.level)
      (by omega) col density shape (N:=127) (E:=4097) (Y:=Y) (by norm_num) norm (analytic_relative_cap col.level) guard
    apply budget.trans
    apply mul_le_mul_of_nonneg_left _ yp
    simp only [count,found,Option.map_some,Option.getD_some]
    linarith only [cap]
  have total : (∑ i ∈ Icc 51 234, (count i:ℝ))≤10550 := by
    rw [←Nat.cast_sum]
    exact_mod_cast analytic_marker_rectangles
  have arithmetic : (∑ i∈Icc 51 234, (2413*(count i:ℝ)+4356))≤26258654 := by
    rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
    rw [show (Icc 51 234).card=184 by decide]
    change 2413*(∑ i ∈ Icc 51 234, (count i:ℝ))+(184:ℝ)*4356≤26258654
    calc
      _ ≤ 2413*(10550:ℝ)+(184:ℝ)*4356 := add_le_add_left
        (mul_le_mul_of_nonneg_left total (by norm_num)) _
      _ = _ := by norm_num
  unfold markedSlack
  apply (sum_le_sum each).trans
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left arithmetic yp

#print axioms markedSlack_bound

end OppermannP2.AdaptiveD9CompactBand2096Through2110
