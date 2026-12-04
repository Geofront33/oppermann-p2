import TerminalSpatialReplay.D9TerminalSpatialCheck2249A
import TerminalSpatialReplay.D9TerminalSpatialCheck2249B
import TerminalSpatialReplay.D9TerminalSpatialCheck2249C
import TerminalSpatialReplay.D9TerminalSpatialCheck2249D

/-! The complete spatial certificate for terminal height 2249. -/

namespace OppermannP2.D9Terminal.H2249

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 291
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 355
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 419
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 483
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 547
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 611
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 675
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 739
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 803
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 867
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 931
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 995
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1059
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  exact checkSpan_sound span_checked_13 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 227 1092, anchorWord i = 47572264776 := by
  have joined_1 : ∑ i∈Ico 227 355, anchorWord i = 1202596131 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 227 419, anchorWord i = 2397033585 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 227 483, anchorWord i = 4308291281 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 227 547, anchorWord i = 7475097928 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 227 611, anchorWord i = 11652068087 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 227 675, anchorWord i = 15027877375 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 227 739, anchorWord i = 18143950588 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 227 803, anchorWord i = 20985730445 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 227 867, anchorWord i = 23238648411 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 227 931, anchorWord i = 25776359260 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 227 995, anchorWord i = 30300965180 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 227 1059, anchorWord i = 38252146517 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  exact combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 47572264776
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H2249
