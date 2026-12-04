import TerminalSpatialReplay.D9TerminalSpatialCheck2633A
import TerminalSpatialReplay.D9TerminalSpatialCheck2633B
import TerminalSpatialReplay.D9TerminalSpatialCheck2633C
import TerminalSpatialReplay.D9TerminalSpatialCheck2633D

/-! The complete spatial certificate for terminal height 2633. -/

namespace OppermannP2.D9Terminal.H2633

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 330
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 394
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 458
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 522
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 586
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 650
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 714
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 778
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 842
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 906
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 970
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 1034
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1098
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  by_cases before13 : i < 1162
  · exact checkSpan_sound span_checked_13 (by omega) (by omega)
  by_cases before14 : i < 1226
  · exact checkSpan_sound span_checked_14 (by omega) (by omega)
  exact checkSpan_sound span_checked_15 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 266 1284, anchorWord i = 42067532152 := by
  have joined_1 : ∑ i∈Ico 266 394, anchorWord i = 891128986 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 266 458, anchorWord i = 1519487423 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 266 522, anchorWord i = 2602351416 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 266 586, anchorWord i = 4188410263 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 266 650, anchorWord i = 6649767757 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 266 714, anchorWord i = 9767118276 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 266 778, anchorWord i = 12247679639 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 266 842, anchorWord i = 14522559520 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 266 906, anchorWord i = 16737157423 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 266 970, anchorWord i = 18369973779 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 266 1034, anchorWord i = 20358174973 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 266 1098, anchorWord i = 22347549513 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  have joined_13 : ∑ i∈Ico 266 1162, anchorWord i = 25632433662 :=
    combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)
  have joined_14 : ∑ i∈Ico 266 1226, anchorWord i = 30711533939 :=
    combine_cost anchorWord joined_13 span_cost_14 (by decide) (by decide)
  exact combine_cost anchorWord joined_14 span_cost_15 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 42067532152
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H2633
