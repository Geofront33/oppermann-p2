import OppermannP2.Analytic.AdaptiveD9BandColumnSlack
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.MarkedChord
import OppermannP2.Analytic.AdaptiveD9CompactBand2153Through2168.AnalyticRectangleCount

/-! A single rounding budget for the shared analytic marks. -/

namespace OppermannP2.AdaptiveD9CompactBand2153Through2168

open Finset BrunBudget
open VariableD9MarkerBanks (cell)
open AdaptiveD9VariableMarked (normWord)
open AdaptiveD9CompactRows.MarkersAt210 (markerBank)
open AdaptiveD9CompactMarkerBank.AtCutoff (relativeWord)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem markedSlack_bound {Y : ℝ} (fit : 960 ≤ Y) : markedSlack Y ≤ Y*31348380 := by
  let count := fun i => ((columns i).map fun c => c.modulusEnd-c.early).getD 0
  have yp : 0 ≤ Y := by linarith only [fit]
  have norm : (normWord 210:ℝ)/unit≤131 := by
    apply (div_le_iff₀ (by positivity)).mpr
    norm_num [normWord,fractionWord,ceilDiv,unit]
  have each (i : ℕ) (hi : i∈Icc 52 240) :
      (match columns i with
       | none => 0
       | some col => columnSlack packedPower 210 i (relativeWord markerBank col.level) col Y) ≤
        Y*(2489*(count i:ℝ)+4356) := by
    obtain ⟨lo,high⟩ := mem_Icc.mp hi
    obtain ⟨col,found⟩ := analytic_column i lo high
    rw [found]
    have guard : ((max 210 (4*i):ℕ):ℝ) ≤ Y := by
      apply le_trans _ fit
      have cap : max 210 (4*i)≤960 := max_le (by decide) (Nat.mul_le_mul_left 4 high)
      exact_mod_cast cap
    have decent := analytic_checked lo high found
    have density (r : ℕ) (hr : r∈range col.modulusEnd) : (cell col r).density ≤ unit :=
      analytic_density_cap lo high found ⟨r,mem_range.mp hr⟩
    have shape : ∀ r∈range col.modulusEnd, AdaptiveD9RepricedCells.Valid 2153 i r (cell col r).method := by
      intro r hr
      exact (decent.2.2.2 ⟨r,mem_range.mp hr⟩).2.1
    have cap : (col.modulusEnd:ℝ)≤256 := by exact_mod_cast analytic_column_size lo high found
    have budget := columnSlack_tight (power:=packedPower) compact_packedPower_least
      (Z:=210) (a:=2153) (i:=i) (error:=relativeWord markerBank col.level)
      (by omega) col density shape (N:=131) (E:=4097) (Y:=Y) (by norm_num) norm (analytic_relative_cap col.level) guard
    apply budget.trans
    apply mul_le_mul_of_nonneg_left _ yp
    simp only [count,found,Option.map_some,Option.getD_some]
    linarith only [cap]
  have total : (∑ i ∈ Icc 52 240, (count i:ℝ))≤12264 := by
    rw [←Nat.cast_sum]
    exact_mod_cast analytic_marker_rectangles
  have arithmetic : (∑ i∈Icc 52 240, (2489*(count i:ℝ)+4356))≤31348380 := by
    rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
    rw [show (Icc 52 240).card=189 by decide]
    change 2489*(∑ i ∈ Icc 52 240, (count i:ℝ))+(189:ℝ)*4356≤31348380
    calc
      _ ≤ 2489*(12264:ℝ)+(189:ℝ)*4356 := add_le_add_left
        (mul_le_mul_of_nonneg_left total (by norm_num)) _
      _ = _ := by norm_num
  unfold markedSlack
  apply (sum_le_sum each).trans
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left arithmetic yp

#print axioms markedSlack_bound

end OppermannP2.AdaptiveD9CompactBand2153Through2168
