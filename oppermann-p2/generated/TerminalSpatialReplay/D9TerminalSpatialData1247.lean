import TerminalSpatialReplay.D9TerminalSpatialCheck1247A
import TerminalSpatialReplay.D9TerminalSpatialCheck1247B

/-! The complete spatial certificate for terminal height 1247. -/

namespace OppermannP2.D9Terminal.H1247

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 200
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 264
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 328
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 392
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 456
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 520
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 584
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  exact checkSpan_sound span_checked_7 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 136 586, anchorWord i = 41023927605 := by
  have joined_1 : ∑ i∈Ico 136 264, anchorWord i = 7020150165 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 136 328, anchorWord i = 12691919853 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 136 392, anchorWord i = 18683652809 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 136 456, anchorWord i = 23907375693 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 136 520, anchorWord i = 28720590573 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 136 584, anchorWord i = 40334610991 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  exact combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 41023927605
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1247
