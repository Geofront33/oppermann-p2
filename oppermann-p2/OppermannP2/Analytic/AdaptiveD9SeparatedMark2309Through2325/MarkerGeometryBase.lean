import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.Data

/-! Check a block of stored marker shapes with projections from the common table. -/

namespace OppermannP2.AdaptiveD9SeparatedMark2309Through2325

open BrunBudget
open WeightedFirstMarkedData (Column Cell)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

def DirectRange (i r density : ℕ) : WeightedMarkedCell.Method → Prop
  | .direct .. => density=0 ∨ (-540 ≤ WeightedMarkedD5.exponentNumerator 2309 i r ∧
      WeightedMarkedD5.exponentNumerator 2309 i r ≤ -8)
  | _ => True

private instance (i r density : ℕ) (method : WeightedMarkedCell.Method) :
    Decidable (DirectRange i r density method) := by
  cases method <;> unfold DirectRange <;> infer_instance

def CellGeometry (i r : ℕ) (c : Cell) : Prop :=
  c.proposed ≤ 2^26 ∧ c.density ≤ unit ∧ DirectRange i r c.density c.method

def markerCellCheck (i r : ℕ) (c : Cell) : Bool :=
  Nat.ble c.proposed (2^26) && Nat.ble c.density unit && decide (DirectRange i r c.density c.method)

theorem markerCellCheck_sound {i r : ℕ} {c : Cell} (h : markerCellCheck i r c=true) : CellGeometry i r c := by
  simpa only [markerCellCheck,CellGeometry,Bool.and_eq_true_iff,Nat.ble_eq,decide_eq_true_eq,and_assoc] using h

def MarkerGeometry (i : ℕ) (col : Column) : Prop :=
  col.modulusEnd ≤ 256 ∧
    (col.cells.toList.zipIdx col.early).all (fun c => markerCellCheck i c.2 c.1)=true

def SelectedGeometry (i : ℕ) (selected : Option Column) : Prop :=
  match selected with
  | none => False
  | some col => MarkerGeometry i col

private def markerColumnCheck (i : ℕ) : Option Column→Bool
  | none => false
  | some col => Nat.ble col.modulusEnd 256 &&
      (col.cells.toList.zipIdx col.early).all (fun c => markerCellCheck i c.2 c.1)

private theorem markerColumnCheck_sound {i : ℕ} {col : Option Column} (h : markerColumnCheck i col=true) :
    SelectedGeometry i col := by
  cases col <;> simpa only [markerColumnCheck,SelectedGeometry,MarkerGeometry,Bool.false_eq_true,
    Bool.and_eq_true_iff,Nat.ble_eq] using h

abbrev AnchorGeometry (i : ℕ) : Prop := SelectedGeometry i (columns i)

def MarkerGeometryBlock (start count : ℕ) : Prop :=
  ((markerData.extract (start-59) (start-59+count)).toList.zipIdx start).all
    (fun c => markerColumnCheck c.2 c.1)=true

instance (start count : ℕ) : Decidable (MarkerGeometryBlock start count) := by
  unfold MarkerGeometryBlock
  infer_instance

theorem markerGeometry_of_block {start count i : ℕ} (checked : MarkerGeometryBlock start count)
    (startFit : 59 ≤ start) (lo : start ≤ i) (upper : i < start+count) (hi : i ≤ 262) : AnchorGeometry i := by
  have size : 204 ≤ markerData.size := by decide +kernel
  let j := i-59
  have fit : j < markerData.size := by unfold j; omega
  let selected := markerData[j]
  have equality : columns i=selected := by
    change markerData[j]?.join=selected
    simp only [Array.getElem?_eq_getElem fit,Option.join_some,selected]
  have read : (markerData.extract (start-59) (start-59+count))[i-start]?=some selected := by
    have live : i-start < min (start-59+count) markerData.size - (start-59) := by
      have fitMin : start-59+(i-start) < min (start-59+count) markerData.size :=
        lt_min (by omega) (by omega)
      omega
    rw [Array.getElem?_extract_of_lt live]
    have idx : start-59+(i-start)=j := by unfold j; omega
    simp only [idx,selected]
  have member : (selected,i) ∈ (markerData.extract (start-59) (start-59+count)).toList.zipIdx start :=
    List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨lo,by simpa only [Array.getElem?_toList] using read⟩
  have pass := List.all_eq_true.mp checked (selected,i) member
  change SelectedGeometry i (columns i)
  rw [equality]
  exact markerColumnCheck_sound pass

#print axioms markerGeometry_of_block

end OppermannP2.AdaptiveD9SeparatedMark2309Through2325
