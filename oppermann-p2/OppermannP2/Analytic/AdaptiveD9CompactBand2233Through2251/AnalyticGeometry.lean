import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.MarkerGeometry57
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.MarkerGeometry105
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.MarkerGeometry153
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.MarkerGeometry201
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.MarkerGeometry249
import OppermannP2.Analytic.AdaptiveD9BandPriceMonotone
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.PackedPowers
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.Prices

/-! Bounds on the stored marker shapes, independent of the local height. -/

namespace OppermannP2.AdaptiveD9CompactBand2233Through2251

open Finset BrunBudget LegendreP2
open VariableD9MarkerBanks (cell)
open WeightedFirstMarkedData (Column Cell)
open AdaptiveD9VariableMarked (normWord)
open AdaptiveD9VariableReadouts (markerRow)
open AdaptiveD9CompactRows.MarkersAt231 (markerBank)
open AdaptiveD9CompactMarkerBank.Extended (relativeWord)
open LegendreP2.FiniteSieve.SimdWords (digit fits fits_bound)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

private theorem anchor_geometry (i : ℕ) (lo : 57 ≤ i) (hi : i ≤ 252) : AnchorGeometry i := by
  by_cases next57 : i < 69
  · exact markerGeometry_of_block markerGeometry57 (by decide) (by omega) (by omega) hi
  by_cases next69 : i < 81
  · exact markerGeometry_of_block markerGeometry69 (by decide) (by omega) (by omega) hi
  by_cases next81 : i < 93
  · exact markerGeometry_of_block markerGeometry81 (by decide) (by omega) (by omega) hi
  by_cases next93 : i < 105
  · exact markerGeometry_of_block markerGeometry93 (by decide) (by omega) (by omega) hi
  by_cases next105 : i < 117
  · exact markerGeometry_of_block markerGeometry105 (by decide) (by omega) (by omega) hi
  by_cases next117 : i < 129
  · exact markerGeometry_of_block markerGeometry117 (by decide) (by omega) (by omega) hi
  by_cases next129 : i < 141
  · exact markerGeometry_of_block markerGeometry129 (by decide) (by omega) (by omega) hi
  by_cases next141 : i < 153
  · exact markerGeometry_of_block markerGeometry141 (by decide) (by omega) (by omega) hi
  by_cases next153 : i < 165
  · exact markerGeometry_of_block markerGeometry153 (by decide) (by omega) (by omega) hi
  by_cases next165 : i < 177
  · exact markerGeometry_of_block markerGeometry165 (by decide) (by omega) (by omega) hi
  by_cases next177 : i < 189
  · exact markerGeometry_of_block markerGeometry177 (by decide) (by omega) (by omega) hi
  by_cases next189 : i < 201
  · exact markerGeometry_of_block markerGeometry189 (by decide) (by omega) (by omega) hi
  by_cases next201 : i < 213
  · exact markerGeometry_of_block markerGeometry201 (by decide) (by omega) (by omega) hi
  by_cases next213 : i < 225
  · exact markerGeometry_of_block markerGeometry213 (by decide) (by omega) (by omega) hi
  by_cases next225 : i < 237
  · exact markerGeometry_of_block markerGeometry225 (by decide) (by omega) (by omega) hi
  by_cases next237 : i < 249
  · exact markerGeometry_of_block markerGeometry237 (by decide) (by omega) (by omega) hi
  exact markerGeometry_of_block markerGeometry249 (by decide) (by omega) (by omega) hi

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
    anchorSpatial 231 col ≤ unit := by
  unfold anchorSpatial
  have sum := sum_le_card_nsmul (range col.modulusEnd)
    (fun r => productWord (normWord 231) (cell col r).proposed)
    (productWord (normWord 231) (2^25)) (fun r _ => by
      unfold productWord ceilDiv
      exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (storedCell_geometry stored r).1) _) _))
  rw [card_range,nsmul_eq_mul] at sum
  exact sum.trans ((Nat.mul_le_mul_right _ stored.1).trans (by decide))

theorem analytic_column (i : ℕ) (lo : 57 ≤ i) (hi : i ≤ 252) : ∃ col, columns i=some col := by
  have checked := anchor_geometry i lo hi
  cases available : columns i with
  | none => simp only [AnchorGeometry,available,SelectedGeometry] at checked
  | some c => exact ⟨c,rfl⟩

theorem analytic_checked {i : ℕ} (lo : 57 ≤ i) (hi : i ≤ 252)
    {col : Column} (found : columns i=some col) :
    AdaptiveD9CompactMarkerBank.Extended.Checked markerBank 2233 i col := by
  let certificate := fun option : Option Column => match option with
    | none => True
    | some shape => AdaptiveD9CompactMarkerBank.Extended.Checked markerBank 2233 i shape
  exact Eq.mp (congrArg certificate found) (allMark i lo (hi.trans_lt (by decide : 252 < 275)))

private theorem analytic_spatial_cap_for {power : ℤ→ℕ} (least : ∀ m, ¬ PowerWord m 32 (power m-1))
    {i a : ℕ} (lo : 57 ≤ i) (hi : i ≤ 252) (height : 2233 ≤ a)
    {col : Column} (found : columns i=some col) : spatialSum power 231 a i col ≤ unit := by
  have shape := analytic_checked lo hi found
  have stored : MarkerGeometry i col :=
    Eq.mp (congrArg (SelectedGeometry i) found) (anchor_geometry i lo hi)
  have band : spatialSum power 231 a i col ≤ anchorSpatial 231 col :=
    spatialSum_le_anchor_of_cells (Z:=231) (a₀:=2233) (a:=a) (i:=i) (col:=col) (fun r => (shape.2.2.2 r).2) (power:=power) least height
  exact band.trans (anchor_spatial_cap (i:=i) (col:=col) stored)

theorem compact_packedPower_least (m : ℤ) : ¬ PowerWord m 32 (packedPower m-1) := by
  exact packedPowerWord_least AdaptiveD9CompactBand2000Through2008.exponent_tape_checked m

theorem analytic_spatial_cap {i a : ℕ} (lo : 57 ≤ i) (hi : i ≤ 252) (height : 2233 ≤ a)
    {col : Column} (found : columns i=some col) : spatialSum packedPower 231 a i col ≤ unit :=
  analytic_spatial_cap_for (power:=packedPower) compact_packedPower_least lo hi height found

theorem analytic_density_cap {i : ℕ} (lo : 57 ≤ i) (hi : i ≤ 252)
    {col : Column} (found : columns i=some col) (r : Fin col.modulusEnd) : (cell col r).density ≤ unit := by
  have stored := anchor_geometry i lo hi
  simp only [AnchorGeometry,found,SelectedGeometry] at stored
  exact (storedCell_geometry stored r).2.1

theorem analytic_column_size {i : ℕ} (lo : 57 ≤ i) (hi : i ≤ 252)
    {col : Column} (found : columns i=some col) : col.modulusEnd ≤ 256 := by
  have stored := anchor_geometry i lo hi
  simp only [AnchorGeometry,found,SelectedGeometry] at stored
  exact stored.1

private theorem marker_error_digits : fits 1001 60
    markerBank.errorRow.2=true := by decide +kernel

theorem analytic_relative_cap (j : ℕ) : ((unit+relativeWord markerBank j:ℕ):ℝ)/unit ≤ 4097 := by
  have digit_bound := (fits_bound (by decide) marker_error_digits j).le
  have upper : relativeWord markerBank j ≤ 2^55 := by
    apply (ceilDiv_le_iff_le_mul (by decide : 0<32)).mpr
    exact digit_bound.trans (by decide)
  apply (div_le_iff₀ (by positivity : (0:ℝ)<unit)).mpr
  have total : unit+relativeWord markerBank j ≤ 4097*unit :=
    (Nat.add_le_add_left upper _).trans (by decide)
  exact_mod_cast total

theorem analytic_direct_range {i : ℕ} (lo : 57 ≤ i) (hi : i ≤ 252)
    {col : Column} (found : columns i=some col) (r : Fin col.modulusEnd) (k : Fin 18)
    {l q : ℕ} (direct : (cell col r).method=.direct l q) :
    (cell col r).density=0 ∨ (-483 ≤ WeightedMarkedD5.exponentNumerator (localHeight k) i r ∧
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

end OppermannP2.AdaptiveD9CompactBand2233Through2251
