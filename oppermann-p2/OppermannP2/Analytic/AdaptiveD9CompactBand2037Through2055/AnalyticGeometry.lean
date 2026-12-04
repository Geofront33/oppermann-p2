import OppermannP2.Analytic.AdaptiveD9CompactBand2037Through2055.MarkerGeometry49
import OppermannP2.Analytic.AdaptiveD9CompactBand2037Through2055.MarkerGeometry65
import OppermannP2.Analytic.AdaptiveD9CompactBand2037Through2055.MarkerGeometry81
import OppermannP2.Analytic.AdaptiveD9CompactBand2037Through2055.MarkerGeometry97
import OppermannP2.Analytic.AdaptiveD9CompactBand2037Through2055.MarkerGeometry113
import OppermannP2.Analytic.AdaptiveD9CompactBand2037Through2055.MarkerGeometry129
import OppermannP2.Analytic.AdaptiveD9CompactBand2037Through2055.MarkerGeometry145
import OppermannP2.Analytic.AdaptiveD9CompactBand2037Through2055.MarkerGeometry161
import OppermannP2.Analytic.AdaptiveD9CompactBand2037Through2055.MarkerGeometry177
import OppermannP2.Analytic.AdaptiveD9CompactBand2037Through2055.MarkerGeometry193
import OppermannP2.Analytic.AdaptiveD9CompactBand2037Through2055.MarkerGeometry209
import OppermannP2.Analytic.AdaptiveD9CompactBand2037Through2055.MarkerGeometry225
import OppermannP2.Analytic.AdaptiveD9BandPriceMonotone
import OppermannP2.Analytic.AdaptiveD9CompactBand2037Through2055.PackedPowers
import OppermannP2.Analytic.AdaptiveD9CompactBand2037Through2055.Prices

/-! Bounds on the stored marker shapes, independent of the local height. -/

namespace OppermannP2.AdaptiveD9CompactBand2037Through2055

open Finset BrunBudget LegendreP2
open VariableD9MarkerBanks (cell)
open WeightedFirstMarkedData (Column Cell)
open AdaptiveD9VariableMarked (normWord)
open AdaptiveD9VariableReadouts (markerRow)
open AdaptiveD9CompactRows.MarkersAt198 (markerBank)
open AdaptiveD9CompactMarkerBank.AtCutoff (relativeWord)
open LegendreP2.FiniteSieve.SimdWords (digit fits fits_bound)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

private theorem anchor_geometry (i : ℕ) (lo : 49 ≤ i) (hi : i ≤ 227) : AnchorGeometry i := by
  by_cases next49 : i < 65
  · exact markerGeometry_of_block markerGeometry49 (by decide) (by omega) (by omega) hi
  by_cases next65 : i < 81
  · exact markerGeometry_of_block markerGeometry65 (by decide) (by omega) (by omega) hi
  by_cases next81 : i < 97
  · exact markerGeometry_of_block markerGeometry81 (by decide) (by omega) (by omega) hi
  by_cases next97 : i < 113
  · exact markerGeometry_of_block markerGeometry97 (by decide) (by omega) (by omega) hi
  by_cases next113 : i < 129
  · exact markerGeometry_of_block markerGeometry113 (by decide) (by omega) (by omega) hi
  by_cases next129 : i < 145
  · exact markerGeometry_of_block markerGeometry129 (by decide) (by omega) (by omega) hi
  by_cases next145 : i < 161
  · exact markerGeometry_of_block markerGeometry145 (by decide) (by omega) (by omega) hi
  by_cases next161 : i < 177
  · exact markerGeometry_of_block markerGeometry161 (by decide) (by omega) (by omega) hi
  by_cases next177 : i < 193
  · exact markerGeometry_of_block markerGeometry177 (by decide) (by omega) (by omega) hi
  by_cases next193 : i < 209
  · exact markerGeometry_of_block markerGeometry193 (by decide) (by omega) (by omega) hi
  by_cases next209 : i < 225
  · exact markerGeometry_of_block markerGeometry209 (by decide) (by omega) (by omega) hi
  exact markerGeometry_of_block markerGeometry225 (by decide) (by omega) (by omega) hi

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
    anchorSpatial 198 col ≤ unit := by
  unfold anchorSpatial
  have sum := sum_le_card_nsmul (range col.modulusEnd)
    (fun r => productWord (normWord 198) (cell col r).proposed)
    (productWord (normWord 198) (2^25)) (fun r _ => by
      unfold productWord ceilDiv
      exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (storedCell_geometry stored r).1) _) _))
  rw [card_range,nsmul_eq_mul] at sum
  exact sum.trans ((Nat.mul_le_mul_right _ stored.1).trans (by decide))

theorem analytic_column (i : ℕ) (lo : 49 ≤ i) (hi : i ≤ 227) : ∃ col, columns i=some col := by
  have checked := anchor_geometry i lo hi
  cases available : columns i with
  | none => simp only [AnchorGeometry,available,SelectedGeometry] at checked
  | some c => exact ⟨c,rfl⟩

theorem analytic_checked {i : ℕ} (lo : 49 ≤ i) (hi : i ≤ 227)
    {col : Column} (found : columns i=some col) :
    AdaptiveD9CompactMarkerBank.AtCutoff.Checked markerBank 2037 i col := by
  let certificate := fun option : Option Column => match option with
    | none => True
    | some shape => AdaptiveD9CompactMarkerBank.AtCutoff.Checked markerBank 2037 i shape
  exact Eq.mp (congrArg certificate found) (allMark i lo (hi.trans_lt (by decide : 227 < 252)))

private theorem analytic_spatial_cap_for {power : ℤ→ℕ} (least : ∀ m, ¬ PowerWord m 32 (power m-1))
    {i a : ℕ} (lo : 49 ≤ i) (hi : i ≤ 227) (height : 2037 ≤ a)
    {col : Column} (found : columns i=some col) : spatialSum power 198 a i col ≤ unit := by
  have shape := analytic_checked lo hi found
  have stored : MarkerGeometry i col :=
    Eq.mp (congrArg (SelectedGeometry i) found) (anchor_geometry i lo hi)
  have band : spatialSum power 198 a i col ≤ anchorSpatial 198 col :=
    spatialSum_le_anchor (Z:=198) (a₀:=2037) (a:=a) (i:=i) markerBank (col:=col) shape (power:=power) least height
  exact band.trans (anchor_spatial_cap (i:=i) (col:=col) stored)

theorem compact_packedPower_least (m : ℤ) : ¬ PowerWord m 32 (packedPower m-1) := by
  exact packedPowerWord_least AdaptiveD9CompactBand2000Through2008.exponent_tape_checked m

theorem analytic_spatial_cap {i a : ℕ} (lo : 49 ≤ i) (hi : i ≤ 227) (height : 2037 ≤ a)
    {col : Column} (found : columns i=some col) : spatialSum packedPower 198 a i col ≤ unit :=
  analytic_spatial_cap_for (power:=packedPower) compact_packedPower_least lo hi height found

theorem analytic_density_cap {i : ℕ} (lo : 49 ≤ i) (hi : i ≤ 227)
    {col : Column} (found : columns i=some col) (r : Fin col.modulusEnd) : (cell col r).density ≤ unit := by
  have stored := anchor_geometry i lo hi
  simp only [AnchorGeometry,found,SelectedGeometry] at stored
  exact (storedCell_geometry stored r).2.1

theorem analytic_column_size {i : ℕ} (lo : 49 ≤ i) (hi : i ≤ 227)
    {col : Column} (found : columns i=some col) : col.modulusEnd ≤ 256 := by
  have stored := anchor_geometry i lo hi
  simp only [AnchorGeometry,found,SelectedGeometry] at stored
  exact stored.1

private theorem marker_error_digits : fits 1001 60
    AdaptiveD9CompactRows.MarkersAt198.SignedError.row198.2=true := by decide +kernel

theorem analytic_relative_cap (j : ℕ) : ((unit+relativeWord markerBank j:ℕ):ℝ)/unit ≤ 4097 := by
  have digit_bound := (fits_bound (by decide) marker_error_digits j).le
  have upper : relativeWord markerBank j ≤ 2^55 := by
    apply (ceilDiv_le_iff_le_mul (by decide : 0<32)).mpr
    exact digit_bound.trans (by decide)
  apply (div_le_iff₀ (by positivity : (0:ℝ)<unit)).mpr
  have total : unit+relativeWord markerBank j ≤ 4097*unit :=
    (Nat.add_le_add_left upper _).trans (by decide)
  exact_mod_cast total

theorem analytic_direct_range {i : ℕ} (lo : 49 ≤ i) (hi : i ≤ 227)
    {col : Column} (found : columns i=some col) (r : Fin col.modulusEnd) (k : Fin 18)
    {l q : ℕ} (direct : (cell col r).method=.direct l q) :
    (cell col r).density=0 ∨ (-320 ≤ WeightedMarkedD5.exponentNumerator (localHeight k) i r ∧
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

end OppermannP2.AdaptiveD9CompactBand2037Through2055
