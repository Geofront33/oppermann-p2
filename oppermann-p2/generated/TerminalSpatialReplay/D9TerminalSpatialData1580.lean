import TerminalSpatialReplay.D9TerminalSpatialCheck1580A
import TerminalSpatialReplay.D9TerminalSpatialCheck1580B
import TerminalSpatialReplay.D9TerminalSpatialCheck1580C

/-! The complete spatial certificate for terminal height 1580. -/

namespace OppermannP2.D9Terminal.H1580

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 223
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 287
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 351
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 415
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 479
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 543
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 607
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 671
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 735
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  exact checkSpan_sound span_checked_9 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 159 761, anchorWord i = 98797674604 := by
  have joined_1 : ∑ i∈Ico 159 287, anchorWord i = 2564752296 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 159 351, anchorWord i = 6488303402 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 159 415, anchorWord i = 16135499228 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 159 479, anchorWord i = 23596305985 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 159 543, anchorWord i = 29699861279 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 159 607, anchorWord i = 36719905929 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 159 671, anchorWord i = 47561254823 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 159 735, anchorWord i = 68497078048 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  exact combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 98797674604
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1580
