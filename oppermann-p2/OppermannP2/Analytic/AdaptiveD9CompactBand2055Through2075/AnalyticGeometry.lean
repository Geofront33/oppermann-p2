import OppermannP2.Analytic.AdaptiveD9CompactBand2055Through2075.MarkerGeometry50
import OppermannP2.Analytic.AdaptiveD9CompactBand2055Through2075.MarkerGeometry66
import OppermannP2.Analytic.AdaptiveD9CompactBand2055Through2075.MarkerGeometry82
import OppermannP2.Analytic.AdaptiveD9CompactBand2055Through2075.MarkerGeometry98
import OppermannP2.Analytic.AdaptiveD9CompactBand2055Through2075.MarkerGeometry114
import OppermannP2.Analytic.AdaptiveD9CompactBand2055Through2075.MarkerGeometry130
import OppermannP2.Analytic.AdaptiveD9CompactBand2055Through2075.MarkerGeometry146
import OppermannP2.Analytic.AdaptiveD9CompactBand2055Through2075.MarkerGeometry162
import OppermannP2.Analytic.AdaptiveD9CompactBand2055Through2075.MarkerGeometry178
import OppermannP2.Analytic.AdaptiveD9CompactBand2055Through2075.MarkerGeometry194
import OppermannP2.Analytic.AdaptiveD9CompactBand2055Through2075.MarkerGeometry210
import OppermannP2.Analytic.AdaptiveD9CompactBand2055Through2075.MarkerGeometry226
import OppermannP2.Analytic.AdaptiveD9BandPriceMonotone
import OppermannP2.Analytic.AdaptiveD9CompactBand2055Through2075.PackedPowers
import OppermannP2.Analytic.AdaptiveD9CompactBand2055Through2075.Prices

/-! Bounds on the stored marker shapes, independent of the local height. -/

namespace OppermannP2.AdaptiveD9CompactBand2055Through2075

open Finset BrunBudget LegendreP2
open VariableD9MarkerBanks (cell)
open WeightedFirstMarkedData (Column Cell)
open AdaptiveD9VariableMarked (normWord)
open AdaptiveD9VariableReadouts (markerRow)
open AdaptiveD9CompactRows.MarkersAt200 (markerBank)
open AdaptiveD9CompactMarkerBank.AtCutoff (relativeWord)
open LegendreP2.FiniteSieve.SimdWords (digit fits fits_bound)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

private theorem anchor_geometry (i : ℕ) (lo : 50 ≤ i) (hi : i ≤ 229) : AnchorGeometry i := by
  by_cases next50 : i < 66
  · exact markerGeometry_of_block markerGeometry50 (by decide) (by omega) (by omega) hi
  by_cases next66 : i < 82
  · exact markerGeometry_of_block markerGeometry66 (by decide) (by omega) (by omega) hi
  by_cases next82 : i < 98
  · exact markerGeometry_of_block markerGeometry82 (by decide) (by omega) (by omega) hi
  by_cases next98 : i < 114
  · exact markerGeometry_of_block markerGeometry98 (by decide) (by omega) (by omega) hi
  by_cases next114 : i < 130
  · exact markerGeometry_of_block markerGeometry114 (by decide) (by omega) (by omega) hi
  by_cases next130 : i < 146
  · exact markerGeometry_of_block markerGeometry130 (by decide) (by omega) (by omega) hi
  by_cases next146 : i < 162
  · exact markerGeometry_of_block markerGeometry146 (by decide) (by omega) (by omega) hi
  by_cases next162 : i < 178
  · exact markerGeometry_of_block markerGeometry162 (by decide) (by omega) (by omega) hi
  by_cases next178 : i < 194
  · exact markerGeometry_of_block markerGeometry178 (by decide) (by omega) (by omega) hi
  by_cases next194 : i < 210
  · exact markerGeometry_of_block markerGeometry194 (by decide) (by omega) (by omega) hi
  by_cases next210 : i < 226
  · exact markerGeometry_of_block markerGeometry210 (by decide) (by omega) (by omega) hi
  exact markerGeometry_of_block markerGeometry226 (by decide) (by omega) (by omega) hi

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
    anchorSpatial 200 col ≤ unit := by
  unfold anchorSpatial
  have sum := sum_le_card_nsmul (range col.modulusEnd)
    (fun r => productWord (normWord 200) (cell col r).proposed)
    (productWord (normWord 200) (2^25)) (fun r _ => by
      unfold productWord ceilDiv
      exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (storedCell_geometry stored r).1) _) _))
  rw [card_range,nsmul_eq_mul] at sum
  exact sum.trans ((Nat.mul_le_mul_right _ stored.1).trans (by decide))

theorem analytic_column (i : ℕ) (lo : 50 ≤ i) (hi : i ≤ 229) : ∃ col, columns i=some col := by
  have checked := anchor_geometry i lo hi
  cases available : columns i with
  | none => simp only [AnchorGeometry,available,SelectedGeometry] at checked
  | some c => exact ⟨c,rfl⟩

theorem analytic_checked {i : ℕ} (lo : 50 ≤ i) (hi : i ≤ 229)
    {col : Column} (found : columns i=some col) :
    AdaptiveD9CompactMarkerBank.AtCutoff.Checked markerBank 2055 i col := by
  let certificate := fun option : Option Column => match option with
    | none => True
    | some shape => AdaptiveD9CompactMarkerBank.AtCutoff.Checked markerBank 2055 i shape
  exact Eq.mp (congrArg certificate found) (allMark i lo (hi.trans_lt (by decide : 229 < 254)))

private theorem analytic_spatial_cap_for {power : ℤ→ℕ} (least : ∀ m, ¬ PowerWord m 32 (power m-1))
    {i a : ℕ} (lo : 50 ≤ i) (hi : i ≤ 229) (height : 2055 ≤ a)
    {col : Column} (found : columns i=some col) : spatialSum power 200 a i col ≤ unit := by
  have shape := analytic_checked lo hi found
  have stored : MarkerGeometry i col :=
    Eq.mp (congrArg (SelectedGeometry i) found) (anchor_geometry i lo hi)
  have band : spatialSum power 200 a i col ≤ anchorSpatial 200 col :=
    spatialSum_le_anchor (Z:=200) (a₀:=2055) (a:=a) (i:=i) markerBank (col:=col) shape (power:=power) least height
  exact band.trans (anchor_spatial_cap (i:=i) (col:=col) stored)

theorem compact_packedPower_least (m : ℤ) : ¬ PowerWord m 32 (packedPower m-1) := by
  exact packedPowerWord_least AdaptiveD9CompactBand2000Through2008.exponent_tape_checked m

theorem analytic_spatial_cap {i a : ℕ} (lo : 50 ≤ i) (hi : i ≤ 229) (height : 2055 ≤ a)
    {col : Column} (found : columns i=some col) : spatialSum packedPower 200 a i col ≤ unit :=
  analytic_spatial_cap_for (power:=packedPower) compact_packedPower_least lo hi height found

theorem analytic_density_cap {i : ℕ} (lo : 50 ≤ i) (hi : i ≤ 229)
    {col : Column} (found : columns i=some col) (r : Fin col.modulusEnd) : (cell col r).density ≤ unit := by
  have stored := anchor_geometry i lo hi
  simp only [AnchorGeometry,found,SelectedGeometry] at stored
  exact (storedCell_geometry stored r).2.1

theorem analytic_column_size {i : ℕ} (lo : 50 ≤ i) (hi : i ≤ 229)
    {col : Column} (found : columns i=some col) : col.modulusEnd ≤ 256 := by
  have stored := anchor_geometry i lo hi
  simp only [AnchorGeometry,found,SelectedGeometry] at stored
  exact stored.1

private theorem marker_error_digits : fits 1001 60
    AdaptiveD9CompactRows.MarkersAt200.SignedError.row200.2=true := by decide +kernel

theorem analytic_relative_cap (j : ℕ) : ((unit+relativeWord markerBank j:ℕ):ℝ)/unit ≤ 4097 := by
  have digit_bound := (fits_bound (by decide) marker_error_digits j).le
  have upper : relativeWord markerBank j ≤ 2^55 := by
    apply (ceilDiv_le_iff_le_mul (by decide : 0<32)).mpr
    exact digit_bound.trans (by decide)
  apply (div_le_iff₀ (by positivity : (0:ℝ)<unit)).mpr
  have total : unit+relativeWord markerBank j ≤ 4097*unit :=
    (Nat.add_le_add_left upper _).trans (by decide)
  exact_mod_cast total

theorem analytic_direct_range {i : ℕ} (lo : 50 ≤ i) (hi : i ≤ 229)
    {col : Column} (found : columns i=some col) (r : Fin col.modulusEnd) (k : Fin 20)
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

end OppermannP2.AdaptiveD9CompactBand2055Through2075
