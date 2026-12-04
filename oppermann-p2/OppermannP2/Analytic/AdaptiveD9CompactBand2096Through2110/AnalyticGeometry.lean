import OppermannP2.Analytic.AdaptiveD9CompactBand2096Through2110.MarkerGeometry51
import OppermannP2.Analytic.AdaptiveD9CompactBand2096Through2110.MarkerGeometry67
import OppermannP2.Analytic.AdaptiveD9CompactBand2096Through2110.MarkerGeometry83
import OppermannP2.Analytic.AdaptiveD9CompactBand2096Through2110.MarkerGeometry99
import OppermannP2.Analytic.AdaptiveD9CompactBand2096Through2110.MarkerGeometry115
import OppermannP2.Analytic.AdaptiveD9CompactBand2096Through2110.MarkerGeometry131
import OppermannP2.Analytic.AdaptiveD9CompactBand2096Through2110.MarkerGeometry147
import OppermannP2.Analytic.AdaptiveD9CompactBand2096Through2110.MarkerGeometry163
import OppermannP2.Analytic.AdaptiveD9CompactBand2096Through2110.MarkerGeometry179
import OppermannP2.Analytic.AdaptiveD9CompactBand2096Through2110.MarkerGeometry195
import OppermannP2.Analytic.AdaptiveD9CompactBand2096Through2110.MarkerGeometry203
import OppermannP2.Analytic.AdaptiveD9CompactBand2096Through2110.MarkerGeometry211
import OppermannP2.Analytic.AdaptiveD9CompactBand2096Through2110.MarkerGeometry227
import OppermannP2.Analytic.AdaptiveD9BandPriceMonotone
import OppermannP2.Analytic.AdaptiveD9CompactBand2096Through2110.PackedPowers
import OppermannP2.Analytic.AdaptiveD9CompactBand2096Through2110.Prices

/-! Bounds on the stored marker shapes, independent of the local height. -/

namespace OppermannP2.AdaptiveD9CompactBand2096Through2110

open Finset BrunBudget LegendreP2
open VariableD9MarkerBanks (cell)
open WeightedFirstMarkedData (Column Cell)
open AdaptiveD9VariableMarked (normWord)
open AdaptiveD9VariableReadouts (markerRow)
open AdaptiveD9CompactRows.MarkersAt204 (markerBank)
open AdaptiveD9CompactMarkerBank.AtCutoff (relativeWord)
open LegendreP2.FiniteSieve.SimdWords (digit fits fits_bound)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

private theorem anchor_geometry (i : ℕ) (lo : 51 ≤ i) (hi : i ≤ 234) : AnchorGeometry i := by
  by_cases next51 : i < 67
  · exact markerGeometry_of_block markerGeometry51 (by decide) (by omega) (by omega) hi
  by_cases next67 : i < 83
  · exact markerGeometry_of_block markerGeometry67 (by decide) (by omega) (by omega) hi
  by_cases next83 : i < 99
  · exact markerGeometry_of_block markerGeometry83 (by decide) (by omega) (by omega) hi
  by_cases next99 : i < 115
  · exact markerGeometry_of_block markerGeometry99 (by decide) (by omega) (by omega) hi
  by_cases next115 : i < 131
  · exact markerGeometry_of_block markerGeometry115 (by decide) (by omega) (by omega) hi
  by_cases next131 : i < 147
  · exact markerGeometry_of_block markerGeometry131 (by decide) (by omega) (by omega) hi
  by_cases next147 : i < 163
  · exact markerGeometry_of_block markerGeometry147 (by decide) (by omega) (by omega) hi
  by_cases next163 : i < 179
  · exact markerGeometry_of_block markerGeometry163 (by decide) (by omega) (by omega) hi
  by_cases next179 : i < 195
  · exact markerGeometry_of_block markerGeometry179 (by decide) (by omega) (by omega) hi
  by_cases next195 : i < 203
  · exact markerGeometry_of_block markerGeometry195 (by decide) (by omega) (by omega) hi
  by_cases next203 : i < 211
  · exact markerGeometry_of_block markerGeometry203 (by decide) (by omega) (by omega) hi
  by_cases next211 : i < 227
  · exact markerGeometry_of_block markerGeometry211 (by decide) (by omega) (by omega) hi
  exact markerGeometry_of_block markerGeometry227 (by decide) (by omega) (by omega) hi

private theorem storedCell_geometry {i : ℕ} {col : Column} (stored : MarkerGeometry i col) (r : ℕ) :
    CellGeometry i r (cell col r) := by
  unfold cell
  by_cases early : r<col.early
  · rw [ite_eq_left early]
    exact ⟨by decide,le_rfl,trivial⟩
  rw [ite_eq_right early]
  cases find : col.cells[r-col.early]? with
  | none =>
    exact ⟨by decide,le_rfl,trivial⟩
  | some c =>
    have mem : (c,r) ∈ col.cells.toList.zipIdx col.early :=
      List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨by omega,by simpa only [Array.getElem?_toList] using find⟩
    exact markerCellCheck_sound (List.all_eq_true.mp stored.2 (c,r) mem)

private theorem anchor_spatial_cap {i : ℕ} {col : Column} (stored : MarkerGeometry i col) :
    anchorSpatial 204 col ≤ unit := by
  unfold anchorSpatial
  have sum := sum_le_card_nsmul (range col.modulusEnd)
    (fun r => productWord (normWord 204) (cell col r).proposed)
    (productWord (normWord 204) (2^25)) (fun r _ => by
      unfold productWord ceilDiv
      exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (storedCell_geometry stored r).1) _) _))
  rw [card_range,nsmul_eq_mul] at sum
  exact sum.trans ((Nat.mul_le_mul_right _ stored.1).trans (by decide))

theorem analytic_column (i : ℕ) (lo : 51 ≤ i) (hi : i ≤ 234) : ∃ col, columns i=some col := by
  have checked := anchor_geometry i lo hi
  cases available : columns i with
  | none => simp only [AnchorGeometry,available,SelectedGeometry] at checked
  | some c => exact ⟨c,rfl⟩

theorem analytic_checked {i : ℕ} (lo : 51 ≤ i) (hi : i ≤ 234)
    {col : Column} (found : columns i=some col) :
    AdaptiveD9CompactMarkerBank.AtCutoff.Checked markerBank 2096 i col := by
  let certificate := fun option : Option Column => match option with
    | none => True
    | some shape => AdaptiveD9CompactMarkerBank.AtCutoff.Checked markerBank 2096 i shape
  exact Eq.mp (congrArg certificate found) (allMark i lo (hi.trans_lt (by decide : 234 < 258)))

private theorem analytic_spatial_cap_for {power : ℤ→ℕ} (least : ∀ m, ¬ PowerWord m 32 (power m-1))
    {i a : ℕ} (lo : 51 ≤ i) (hi : i ≤ 234) (height : 2096 ≤ a)
    {col : Column} (found : columns i=some col) : spatialSum power 204 a i col ≤ unit := by
  have shape := analytic_checked lo hi found
  have stored : MarkerGeometry i col :=
    Eq.mp (congrArg (SelectedGeometry i) found) (anchor_geometry i lo hi)
  have band : spatialSum power 204 a i col ≤ anchorSpatial 204 col :=
    spatialSum_le_anchor (Z:=204) (a₀:=2096) (a:=a) (i:=i) markerBank (col:=col) shape (power:=power) least height
  exact band.trans (anchor_spatial_cap (i:=i) (col:=col) stored)

theorem compact_packedPower_least (m : ℤ) : ¬ PowerWord m 32 (packedPower m-1) := by
  exact packedPowerWord_least AdaptiveD9CompactBand2000Through2008.exponent_tape_checked m

theorem analytic_spatial_cap {i a : ℕ} (lo : 51 ≤ i) (hi : i ≤ 234) (height : 2096 ≤ a)
    {col : Column} (found : columns i=some col) : spatialSum packedPower 204 a i col ≤ unit :=
  analytic_spatial_cap_for (power:=packedPower) compact_packedPower_least lo hi height found

theorem analytic_density_cap {i : ℕ} (lo : 51 ≤ i) (hi : i ≤ 234)
    {col : Column} (found : columns i=some col) (r : Fin col.modulusEnd) : (cell col r).density ≤ unit := by
  have stored := anchor_geometry i lo hi
  simp only [AnchorGeometry,found,SelectedGeometry] at stored
  exact (storedCell_geometry stored r).2.1

theorem analytic_column_size {i : ℕ} (lo : 51 ≤ i) (hi : i ≤ 234)
    {col : Column} (found : columns i=some col) : col.modulusEnd ≤ 256 := by
  have stored := anchor_geometry i lo hi
  simp only [AnchorGeometry,found,SelectedGeometry] at stored
  exact stored.1

private theorem marker_error_digits : fits 1001 60
    AdaptiveD9CompactRows.MarkersAt204.SignedError.row204.2=true := by decide +kernel

theorem analytic_relative_cap (j : ℕ) : ((unit+relativeWord markerBank j:ℕ):ℝ)/unit ≤ 4097 := by
  have digit_bound := (fits_bound (by decide) marker_error_digits j).le
  have upper : relativeWord markerBank j ≤ 2^55 := by
    apply (ceilDiv_le_iff_le_mul (by decide : 0<32)).mpr
    exact digit_bound.trans (by decide)
  apply (div_le_iff₀ (by positivity : (0:ℝ)<unit)).mpr
  have total : unit+relativeWord markerBank j ≤ 4097*unit :=
    (Nat.add_le_add_left upper _).trans (by decide)
  exact_mod_cast total

theorem analytic_direct_range {i : ℕ} (lo : 51 ≤ i) (hi : i ≤ 234)
    {col : Column} (found : columns i=some col) (r : Fin col.modulusEnd) (k : Fin 14)
    {l q : ℕ} (direct : (cell col r).method=.direct l q) :
    (cell col r).density=0 ∨ (-343 ≤ WeightedMarkedD5.exponentNumerator (localHeight k) i r ∧
      WeightedMarkedD5.exponentNumerator (localHeight k) i r ≤ -8) := by
  have stored := anchor_geometry i lo hi
  simp only [AnchorGeometry,found,SelectedGeometry] at stored
  have fit := k.isLt
  have legal := (storedCell_geometry stored r).2.2
  rw [direct] at legal
  rcases legal with zero|range
  · exact Or.inl zero
  · unfold WeightedMarkedD5.exponentNumerator at range ⊢
    unfold localHeight
    omega

#print axioms analytic_column
#print axioms analytic_spatial_cap
#print axioms analytic_density_cap
#print axioms analytic_relative_cap
#print axioms analytic_direct_range

end OppermannP2.AdaptiveD9CompactBand2096Through2110
