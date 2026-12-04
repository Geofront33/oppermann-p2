import TerminalSpatialReplay.D9TerminalSpatialCheck2123A
import TerminalSpatialReplay.D9TerminalSpatialCheck2123B
import TerminalSpatialReplay.D9TerminalSpatialCheck2123C
import TerminalSpatialReplay.D9TerminalSpatialCheck2123D

/-! The complete spatial certificate for terminal height 2123. -/

namespace OppermannP2.D9Terminal.H2123

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 278
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 342
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 406
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 470
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 534
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 598
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 662
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 726
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 790
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 854
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 918
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 982
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  exact checkSpan_sound span_checked_12 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 214 1029, anchorWord i = 50411182134 := by
  have joined_1 : ∑ i∈Ico 214 342, anchorWord i = 1395539338 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 214 406, anchorWord i = 2875531103 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 214 470, anchorWord i = 5318573205 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 214 534, anchorWord i = 9340704842 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 214 598, anchorWord i = 14017360320 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 214 662, anchorWord i = 17645357260 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 214 726, anchorWord i = 21113376183 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 214 790, anchorWord i = 23681440584 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 214 854, anchorWord i = 26651858885 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 214 918, anchorWord i = 30766497674 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 214 982, anchorWord i = 37997594528 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  exact combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 50411182134
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H2123
