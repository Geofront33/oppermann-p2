import OppermannP2.Analytic.AdaptiveD9ExtendedFastMarkerAnchor
import OppermannP2.Analytic.AdaptiveD9BandColumnModel
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.CommonChord
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.FastPowers

/-! Exact integer endpoint computations. Constant early cells are summed
in one operation. Both analytic sides may be checked by adjacent blocks. -/

namespace OppermannP2.AdaptiveD9SeparatedMark2293Through2309

open Finset BrunBudget
open WeightedFirstMarkedData (Column)
open VariableD9MarkerBanks (cell)
open AdaptiveD9RepricedCells (withPower)
open AdaptiveD9CompactMarkerBank.Extended (relativeWord bandMarkWordSeparated separatedWord)
open AdaptiveD9CompactRows.MarkersAt239 (markerBank)
open AdaptiveD9VariableMarked (normWord spatialWord)
open AdaptiveD9VariableMarkGeometry (capWord)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

noncomputable section

private def spatialCell (a i : ℕ) (col : Column) (r : ℕ) : ℕ :=
  productWord (normWord 239) (separatedWord i r (cell col r).density (withPower fastPackedPower a i r (cell col r).method))

private def fastSpatialMarks (a i : ℕ) (col : Column) : ℕ :=
  let early := min col.early col.modulusEnd
  early*productWord (normWord 239) 1+
    ∑ r∈range (col.modulusEnd-early), spatialCell a i col (early+r)

private theorem fastSpatialMarks_eq_fast (a i : ℕ) (col : Column) :
    fastSpatialMarks a i col=spatialSeparatedSum fastPackedPower 239 a i col := by
  let early := min col.early col.modulusEnd
  have split : early+(col.modulusEnd-early)=col.modulusEnd := Nat.add_sub_of_le (min_le_right ..)
  change early*productWord (normWord 239) 1+
    (∑ r∈range (col.modulusEnd-early), spatialCell a i col (early+r))=
      ∑ r∈range col.modulusEnd, spatialCell a i col r
  have summed := sum_range_add (spatialCell a i col) early (col.modulusEnd-early)
  rw [split] at summed
  rw [summed]
  have same : (∑ r∈range early, spatialCell a i col r)=early*productWord (normWord 239) 1 := by
    calc
      _ = ∑ _r∈range early, productWord (normWord 239) 1 := by
        apply sum_congr rfl
        intro r hr
        have init : r < col.early := (mem_range.mp hr).trans_le (min_le_left ..)
        unfold spatialCell cell
        rw [ite_eq_left init]
        rfl
      _ = _ := by simp
  rw [same]

private theorem fastSpatialMarks_eq (a i : ℕ) (col : Column) :
    fastSpatialMarks a i col=spatialSeparatedSum packedPower 239 a i col :=
  (fastSpatialMarks_eq_fast a i col).trans
    (congrArg (fun power => spatialSeparatedSum power 239 a i col) (funext fastPackedPower_eq))

private def fastMarkedOn (k : Fin 16) (i : ℕ) : Option Column→ℕ
  | none => markedForOn packedPower k i none
  | some col =>
    AdaptiveD9IntegratedMarker.harmonic 239 (trim k) i (relativeWord markerBank col.level)+
      productWord (capWord 239 (trim k) i) (fastSpatialMarks (localHeight k) i col)

private theorem fastMarkedOn_eq (k : Fin 16) (i : ℕ) (selected : Option Column) :
    fastMarkedOn k i selected=markedForOn packedPower k i selected := by
  cases selected with
  | none => rfl
  | some col =>
    let use := fun sum => AdaptiveD9IntegratedMarker.harmonic 239 (trim k) i
      (relativeWord markerBank col.level)+productWord (capWord 239 (trim k) i) sum
    exact congrArg use (fastSpatialMarks_eq (localHeight k) i col)

attribute [local irreducible] columns

private def anchorMarkedOn (k : Fin 16) (i : ℕ) : Option Column→ℕ
  | none => fastMarkedOn k i none
  | some col => AdaptiveD9IntegratedMarker.harmonic 239 (trim k) i (relativeWord markerBank col.level)+
      productWord (capWord 239 (trim k) i) (anchorSpatial 239 col)

def fastMarked (k : Fin 16) (i : ℕ) : ℕ :=
  if k.val=0 ∧ i∈Icc 59 262 then anchorMarkedOn k i (columns i)
  else fastMarkedOn k i (columns i)

private theorem anchorMarked_eq (k : Fin 16) (i : ℕ) (atStart : k.val=0)
    (inside : i∈Icc 59 262) :
    anchorMarkedOn k i (columns i)=fastMarkedOn k i (columns i) := by
  have fit := mem_Icc.mp inside
  have checked := allFastMark i fit.1 (by have last := fit.2; omega)
  have height : localHeight k=2293 := by unfold localHeight; omega
  have transfer (selection : Option Column) (ready : match selection with
      | none => True
      | some col => AdaptiveD9CompactMarkerBank.Extended.FastSeparatedChecked markerBank 2293 i col) :
      anchorMarkedOn k i selection=fastMarkedOn k i selection := by
    cases selection with
    | none => rfl
    | some col =>
      have exactSum : fastSpatialMarks (localHeight k) i col=anchorSpatial 239 col := by
        rw [fastSpatialMarks_eq_fast,height]
        exact AdaptiveD9CompactMarkerBank.Extended.FastSeparatedChecked.spatialSum_eq ready
      simp only [anchorMarkedOn,fastMarkedOn,exactSum]
  exact transfer (columns i) checked

theorem fastMarked_eq (k : Fin 16) (i : ℕ) : fastMarked k i=markedFor packedPower k i := by
  unfold fastMarked
  split
  · rename_i first
    exact (anchorMarked_eq k i first.1 first.2).trans (fastMarkedOn_eq k i (columns i))
  · exact fastMarkedOn_eq k i (columns i)

def markedEndpointPart (k : Fin 16) (start count : ℕ) : ℕ :=
  ∑ i∈Ico start (start+count), fastMarked k i

theorem markedEndpoint_whole (k : Fin 16) : markedEndpointPart k 59 204=analyticMarkedFor packedPower k := by
  unfold markedEndpointPart analyticMarkedFor
  simp only [fastMarked_eq]
  congr 1

theorem markedEndpoint_split (k : Fin 16) (start first rest : ℕ) :
    markedEndpointPart k start (first+rest) = markedEndpointPart k start first+markedEndpointPart k (start+first) rest := by
  unfold markedEndpointPart
  simpa only [Nat.add_assoc] using (sum_Ico_consecutive (fastMarked k) (Nat.le_add_right start first)
    (Nat.le_add_right (start+first) rest)).symm

end
end OppermannP2.AdaptiveD9SeparatedMark2293Through2309
