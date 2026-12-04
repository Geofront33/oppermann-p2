import OppermannP2.Analytic.AdaptiveD9BandSeparatedChecks
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkerGeometry59
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkerGeometry67
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkerGeometry75
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkerGeometry83
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkerGeometry91
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkerGeometry99
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkerGeometry107
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkerGeometry115
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkerGeometry123
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkerGeometry131
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkerGeometry139
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkerGeometry147
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkerGeometry155
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkerGeometry163
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkerGeometry171
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkerGeometry179
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkerGeometry187
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkerGeometry195
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkerGeometry203
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkerGeometry211
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkerGeometry219
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkerGeometry227
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkerGeometry235
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkerGeometry243
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkerGeometry251
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.MarkerGeometry259
import OppermannP2.Analytic.AdaptiveD9BandPriceMonotone
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.PackedPowers
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.Prices

/-! Bounds on the stored marker shapes, independent of the local height. -/

namespace OppermannP2.AdaptiveD9SeparatedMark2293Through2309

open Finset BrunBudget LegendreP2
open VariableD9MarkerBanks (cell)
open WeightedFirstMarkedData (Column Cell)
open AdaptiveD9VariableMarked (normWord)
open AdaptiveD9VariableReadouts (markerRow)
open AdaptiveD9CompactRows.MarkersAt239 (markerBank)
open AdaptiveD9CompactMarkerBank.Extended (relativeWord)
open LegendreP2.FiniteSieve.SimdWords (digit fits fits_bound)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

private theorem anchor_geometry (i : ℕ) (lo : 59 ≤ i) (hi : i ≤ 262) : AnchorGeometry i := by
  by_cases next59 : i < 63
  · exact markerGeometry_of_block markerGeometry59 (by decide) (by omega) (by omega) hi
  by_cases next63 : i < 67
  · exact markerGeometry_of_block markerGeometry63 (by decide) (by omega) (by omega) hi
  by_cases next67 : i < 71
  · exact markerGeometry_of_block markerGeometry67 (by decide) (by omega) (by omega) hi
  by_cases next71 : i < 75
  · exact markerGeometry_of_block markerGeometry71 (by decide) (by omega) (by omega) hi
  by_cases next75 : i < 79
  · exact markerGeometry_of_block markerGeometry75 (by decide) (by omega) (by omega) hi
  by_cases next79 : i < 83
  · exact markerGeometry_of_block markerGeometry79 (by decide) (by omega) (by omega) hi
  by_cases next83 : i < 87
  · exact markerGeometry_of_block markerGeometry83 (by decide) (by omega) (by omega) hi
  by_cases next87 : i < 91
  · exact markerGeometry_of_block markerGeometry87 (by decide) (by omega) (by omega) hi
  by_cases next91 : i < 95
  · exact markerGeometry_of_block markerGeometry91 (by decide) (by omega) (by omega) hi
  by_cases next95 : i < 99
  · exact markerGeometry_of_block markerGeometry95 (by decide) (by omega) (by omega) hi
  by_cases next99 : i < 103
  · exact markerGeometry_of_block markerGeometry99 (by decide) (by omega) (by omega) hi
  by_cases next103 : i < 107
  · exact markerGeometry_of_block markerGeometry103 (by decide) (by omega) (by omega) hi
  by_cases next107 : i < 111
  · exact markerGeometry_of_block markerGeometry107 (by decide) (by omega) (by omega) hi
  by_cases next111 : i < 115
  · exact markerGeometry_of_block markerGeometry111 (by decide) (by omega) (by omega) hi
  by_cases next115 : i < 119
  · exact markerGeometry_of_block markerGeometry115 (by decide) (by omega) (by omega) hi
  by_cases next119 : i < 123
  · exact markerGeometry_of_block markerGeometry119 (by decide) (by omega) (by omega) hi
  by_cases next123 : i < 127
  · exact markerGeometry_of_block markerGeometry123 (by decide) (by omega) (by omega) hi
  by_cases next127 : i < 131
  · exact markerGeometry_of_block markerGeometry127 (by decide) (by omega) (by omega) hi
  by_cases next131 : i < 135
  · exact markerGeometry_of_block markerGeometry131 (by decide) (by omega) (by omega) hi
  by_cases next135 : i < 139
  · exact markerGeometry_of_block markerGeometry135 (by decide) (by omega) (by omega) hi
  by_cases next139 : i < 143
  · exact markerGeometry_of_block markerGeometry139 (by decide) (by omega) (by omega) hi
  by_cases next143 : i < 147
  · exact markerGeometry_of_block markerGeometry143 (by decide) (by omega) (by omega) hi
  by_cases next147 : i < 151
  · exact markerGeometry_of_block markerGeometry147 (by decide) (by omega) (by omega) hi
  by_cases next151 : i < 155
  · exact markerGeometry_of_block markerGeometry151 (by decide) (by omega) (by omega) hi
  by_cases next155 : i < 159
  · exact markerGeometry_of_block markerGeometry155 (by decide) (by omega) (by omega) hi
  by_cases next159 : i < 163
  · exact markerGeometry_of_block markerGeometry159 (by decide) (by omega) (by omega) hi
  by_cases next163 : i < 167
  · exact markerGeometry_of_block markerGeometry163 (by decide) (by omega) (by omega) hi
  by_cases next167 : i < 171
  · exact markerGeometry_of_block markerGeometry167 (by decide) (by omega) (by omega) hi
  by_cases next171 : i < 175
  · exact markerGeometry_of_block markerGeometry171 (by decide) (by omega) (by omega) hi
  by_cases next175 : i < 179
  · exact markerGeometry_of_block markerGeometry175 (by decide) (by omega) (by omega) hi
  by_cases next179 : i < 183
  · exact markerGeometry_of_block markerGeometry179 (by decide) (by omega) (by omega) hi
  by_cases next183 : i < 187
  · exact markerGeometry_of_block markerGeometry183 (by decide) (by omega) (by omega) hi
  by_cases next187 : i < 191
  · exact markerGeometry_of_block markerGeometry187 (by decide) (by omega) (by omega) hi
  by_cases next191 : i < 195
  · exact markerGeometry_of_block markerGeometry191 (by decide) (by omega) (by omega) hi
  by_cases next195 : i < 199
  · exact markerGeometry_of_block markerGeometry195 (by decide) (by omega) (by omega) hi
  by_cases next199 : i < 203
  · exact markerGeometry_of_block markerGeometry199 (by decide) (by omega) (by omega) hi
  by_cases next203 : i < 207
  · exact markerGeometry_of_block markerGeometry203 (by decide) (by omega) (by omega) hi
  by_cases next207 : i < 211
  · exact markerGeometry_of_block markerGeometry207 (by decide) (by omega) (by omega) hi
  by_cases next211 : i < 215
  · exact markerGeometry_of_block markerGeometry211 (by decide) (by omega) (by omega) hi
  by_cases next215 : i < 219
  · exact markerGeometry_of_block markerGeometry215 (by decide) (by omega) (by omega) hi
  by_cases next219 : i < 223
  · exact markerGeometry_of_block markerGeometry219 (by decide) (by omega) (by omega) hi
  by_cases next223 : i < 227
  · exact markerGeometry_of_block markerGeometry223 (by decide) (by omega) (by omega) hi
  by_cases next227 : i < 231
  · exact markerGeometry_of_block markerGeometry227 (by decide) (by omega) (by omega) hi
  by_cases next231 : i < 235
  · exact markerGeometry_of_block markerGeometry231 (by decide) (by omega) (by omega) hi
  by_cases next235 : i < 239
  · exact markerGeometry_of_block markerGeometry235 (by decide) (by omega) (by omega) hi
  by_cases next239 : i < 243
  · exact markerGeometry_of_block markerGeometry239 (by decide) (by omega) (by omega) hi
  by_cases next243 : i < 247
  · exact markerGeometry_of_block markerGeometry243 (by decide) (by omega) (by omega) hi
  by_cases next247 : i < 251
  · exact markerGeometry_of_block markerGeometry247 (by decide) (by omega) (by omega) hi
  by_cases next251 : i < 255
  · exact markerGeometry_of_block markerGeometry251 (by decide) (by omega) (by omega) hi
  by_cases next255 : i < 259
  · exact markerGeometry_of_block markerGeometry255 (by decide) (by omega) (by omega) hi
  exact markerGeometry_of_block markerGeometry259 (by decide) (by omega) (by omega) hi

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
    anchorSpatial 239 col ≤ unit := by
  unfold anchorSpatial
  have sum := sum_le_card_nsmul (range col.modulusEnd)
    (fun r => productWord (normWord 239) (cell col r).proposed)
    (productWord (normWord 239) (2^26)) (fun r _ => by
      unfold productWord ceilDiv
      exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (storedCell_geometry stored r).1) _) _))
  rw [card_range,nsmul_eq_mul] at sum
  exact sum.trans ((Nat.mul_le_mul_right _ stored.1).trans (by decide))

theorem analytic_column (i : ℕ) (lo : 59 ≤ i) (hi : i ≤ 262) : ∃ col, columns i=some col := by
  have checked := anchor_geometry i lo hi
  cases available : columns i with
  | none => simp only [AnchorGeometry,available,SelectedGeometry] at checked
  | some c => exact ⟨c,rfl⟩

theorem analytic_checked {i : ℕ} (lo : 59 ≤ i) (hi : i ≤ 262)
    {col : Column} (found : columns i=some col) :
    AdaptiveD9CompactMarkerBank.Extended.SeparatedChecked markerBank 2293 i col := by
  let certificate := fun option : Option Column => match option with
    | none => True
    | some shape => AdaptiveD9CompactMarkerBank.Extended.SeparatedChecked markerBank 2293 i shape
  exact Eq.mp (congrArg certificate found) (allMark i lo (hi.trans_lt (by decide : 262 < 282)))

private theorem analytic_spatial_cap_for {power : ℤ→ℕ} (least : ∀ m, ¬ PowerWord m 32 (power m-1))
    {i a : ℕ} (lo : 59 ≤ i) (hi : i ≤ 262) (height : 2293 ≤ a)
    {col : Column} (found : columns i=some col) : spatialSeparatedSum power 239 a i col ≤ unit := by
  have shape := analytic_checked lo hi found
  have stored : MarkerGeometry i col :=
    Eq.mp (congrArg (SelectedGeometry i) found) (anchor_geometry i lo hi)
  have band : spatialSeparatedSum power 239 a i col ≤ anchorSpatial 239 col :=
    spatialSeparated_le_anchor (Z:=239) (a₀:=2293) (a:=a) (i:=i) (col:=col) (fun r => (shape.2.2.2 r).2) (power:=power) least height
  exact band.trans (anchor_spatial_cap (i:=i) (col:=col) stored)

theorem compact_packedPower_least (m : ℤ) : ¬ PowerWord m 32 (packedPower m-1) := by
  exact packedPowerWord_least AdaptiveD9CompactBand2000Through2008.exponent_tape_checked m

theorem analytic_spatial_cap {i a : ℕ} (lo : 59 ≤ i) (hi : i ≤ 262) (height : 2293 ≤ a)
    {col : Column} (found : columns i=some col) : spatialSeparatedSum packedPower 239 a i col ≤ unit :=
  analytic_spatial_cap_for (power:=packedPower) compact_packedPower_least lo hi height found

theorem analytic_density_cap {i : ℕ} (lo : 59 ≤ i) (hi : i ≤ 262)
    {col : Column} (found : columns i=some col) (r : Fin col.modulusEnd) : (cell col r).density ≤ unit := by
  have stored := anchor_geometry i lo hi
  simp only [AnchorGeometry,found,SelectedGeometry] at stored
  exact (storedCell_geometry stored r).2.1

theorem analytic_column_size {i : ℕ} (lo : 59 ≤ i) (hi : i ≤ 262)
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

theorem analytic_direct_range {i : ℕ} (lo : 59 ≤ i) (hi : i ≤ 262)
    {col : Column} (found : columns i=some col) (r : Fin col.modulusEnd) (k : Fin 16)
    {l q : ℕ} (direct : (cell col r).method=.direct l q) :
    (cell col r).density=0 ∨ (-539 ≤ WeightedMarkedD5.exponentNumerator (localHeight k) i r ∧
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

end OppermannP2.AdaptiveD9SeparatedMark2293Through2309
