import TerminalSpatialReplay.D9TerminalSpatialCheck2590A
import TerminalSpatialReplay.D9TerminalSpatialCheck2590B
import TerminalSpatialReplay.D9TerminalSpatialCheck2590C
import TerminalSpatialReplay.D9TerminalSpatialCheck2590D

/-! The complete spatial certificate for terminal height 2590. -/

namespace OppermannP2.D9Terminal.H2590

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 325
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 389
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 453
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 517
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 581
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 645
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 709
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 773
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 837
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 901
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 965
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 1029
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1093
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  by_cases before13 : i < 1157
  · exact checkSpan_sound span_checked_13 (by omega) (by omega)
  by_cases before14 : i < 1221
  · exact checkSpan_sound span_checked_14 (by omega) (by omega)
  exact checkSpan_sound span_checked_15 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 261 1262, anchorWord i = 42722750245 := by
  have joined_1 : ∑ i∈Ico 261 389, anchorWord i = 972544612 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 261 453, anchorWord i = 1652061836 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 261 517, anchorWord i = 2823178179 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 261 581, anchorWord i = 4551703008 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 261 645, anchorWord i = 7190102493 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 261 709, anchorWord i = 10323754482 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 261 773, anchorWord i = 12827881246 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 261 837, anchorWord i = 15180903771 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 261 901, anchorWord i = 17457459679 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 261 965, anchorWord i = 18997395099 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 261 1029, anchorWord i = 21192180731 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 261 1093, anchorWord i = 23442607461 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  have joined_13 : ∑ i∈Ico 261 1157, anchorWord i = 27157739459 :=
    combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)
  have joined_14 : ∑ i∈Ico 261 1221, anchorWord i = 33390959655 :=
    combine_cost anchorWord joined_13 span_cost_14 (by decide) (by decide)
  exact combine_cost anchorWord joined_14 span_cost_15 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 42722750245
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H2590
