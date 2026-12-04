import OppermannP2.HalfTerminalQuadraticRebate800BandTape

namespace OppermannP2.HalfTerminalQuadratic.Rebate800RightEndpoints

open Rebate800Budget (rowLo rowHi trimAt)
open Rebate800Schedule (count level headSlot recordedStage State headSlot_in headSlot_recorded_score)
open Rebate800FeeData (fees)

set_option Elab.async false
set_option maxRecDepth 50000

instance endpointDominatesDecidable (point : Endpoint) (words : TerminalWords) :
    Decidable (point.Dominates words) := by
  unfold Endpoint.Dominates
  infer_instance

def BandColumn.checkPoints (column : BandColumn) (words : TerminalWords) : Bool :=
  column.bands.all fun band => decide (band.point.Dominates words)

theorem BandColumn.point_dominates {column : BandColumn} {words : TerminalWords}
    (checked : column.checkPoints words = true) {band : EndpointBand} (used : band ∈ column.bands) :
    band.point.Dominates words :=
  of_decide_eq_true (List.all_eq_true.mp checked band used)

theorem HeadUpperBandsAt.of_tape {guard : ℕ} {saved : ℕ → TerminalWords} {columns : List BandColumn}
    (size : columns.length = 6593) (covers : checkBandSlice guard 1600 columns = true)
    (physical : ∀ k, 1600 ≤ k → k < 8193 → ∀ column,
      columns[k-1600]? = some column → column.checkPoints (saved (recordedStage (headSlot k))) = true) :
    HeadUpperBandsAt guard saved := by
  intro i k first last inside
  have fits : k-1600 < columns.length := by omega
  let column := columns[k-1600]'fits
  have here : columns[k-1600]? = some column := List.getElem?_eq_getElem fits
  have score : 1600+(k-1600)=k := by omega
  have admissible := checked_band_column covers here
  rw [score] at admissible
  obtain ⟨band, used, lo, hi, accepted⟩ := exists_band_of_cover (i:=i) (Nat.zero_le _) admissible
  exact ⟨band, lo, hi, accepted, column.point_dominates (physical k first last column here) used⟩

theorem BandColumn.read {guard k n A : ℕ} {i : Fin 544} {column : BandColumn} {words : TerminalWords}
    (early : k < 8193) (coverage : checkCoverAt guard k 0 column.bands = true)
    (physical : State n A (rowLo i) (headSlot k) words) (checks : column.checkPoints words = true) :
    ∃ slot offset state, slot ≤ count ∧ level (recordedStage slot) ≤ k ∧ offset ≤ 512 ∧
      State n A (rowLo i) slot state ∧
      rawOffer state (feeAddress (rowLo i) k offset) (rowHi i-rowLo i+offset) ≤
        (trimAt i*(fees i k+guard):ℕ) := by
  obtain ⟨band, used, lo, hi, accepted⟩ := exists_band_of_cover (i:=i) (Nat.zero_le _) coverage
  exact EndpointBand.read_of_upper early lo hi (headSlot_in k) (headSlot_recorded_score k) physical
    (column.point_dominates checks used) accepted

#print axioms HeadUpperBandsAt.of_tape
#print axioms BandColumn.read

end OppermannP2.HalfTerminalQuadratic.Rebate800RightEndpoints
