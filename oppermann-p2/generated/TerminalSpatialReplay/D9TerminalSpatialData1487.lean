import TerminalSpatialReplay.D9TerminalSpatialCheck1487A
import TerminalSpatialReplay.D9TerminalSpatialCheck1487B
import TerminalSpatialReplay.D9TerminalSpatialCheck1487C

/-! The complete spatial certificate for terminal height 1487. -/

namespace OppermannP2.D9Terminal.H1487

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 212
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 276
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 340
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 404
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 468
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 532
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 596
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 660
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  exact checkSpan_sound span_checked_8 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 148 708, anchorWord i = 75454214823 := by
  have joined_1 : ∑ i∈Ico 148 276, anchorWord i = 4879634369 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 148 340, anchorWord i = 12499677141 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 148 404, anchorWord i = 24820527176 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 148 468, anchorWord i = 33539170811 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 148 532, anchorWord i = 41071744230 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 148 596, anchorWord i = 44872335417 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 148 660, anchorWord i = 57139660690 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  exact combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 75454214823
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1487
