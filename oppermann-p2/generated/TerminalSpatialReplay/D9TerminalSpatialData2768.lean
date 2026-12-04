import TerminalSpatialReplay.D9TerminalSpatialCheck2768A
import TerminalSpatialReplay.D9TerminalSpatialCheck2768B
import TerminalSpatialReplay.D9TerminalSpatialCheck2768C
import TerminalSpatialReplay.D9TerminalSpatialCheck2768D
import TerminalSpatialReplay.D9TerminalSpatialCheck2768E

/-! The complete spatial certificate for terminal height 2768. -/

namespace OppermannP2.D9Terminal.H2768

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 343
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 407
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 471
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 535
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 599
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 663
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 727
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 791
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 855
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 919
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 983
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 1047
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1111
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  by_cases before13 : i < 1175
  · exact checkSpan_sound span_checked_13 (by omega) (by omega)
  by_cases before14 : i < 1239
  · exact checkSpan_sound span_checked_14 (by omega) (by omega)
  by_cases before15 : i < 1303
  · exact checkSpan_sound span_checked_15 (by omega) (by omega)
  exact checkSpan_sound span_checked_16 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 279 1351, anchorWord i = 40520128548 := by
  have joined_1 : ∑ i∈Ico 279 407, anchorWord i = 866415226 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 279 471, anchorWord i = 1442629688 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 279 535, anchorWord i = 2365193933 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 279 599, anchorWord i = 3702220319 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 279 663, anchorWord i = 5642213866 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 279 727, anchorWord i = 8379776319 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 279 791, anchorWord i = 10903677919 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 279 855, anchorWord i = 13070530842 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 279 919, anchorWord i = 15086503835 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 279 983, anchorWord i = 17000538517 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 279 1047, anchorWord i = 18419953388 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 279 1111, anchorWord i = 20238665288 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  have joined_13 : ∑ i∈Ico 279 1175, anchorWord i = 22373705485 :=
    combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)
  have joined_14 : ∑ i∈Ico 279 1239, anchorWord i = 25645172434 :=
    combine_cost anchorWord joined_13 span_cost_14 (by decide) (by decide)
  have joined_15 : ∑ i∈Ico 279 1303, anchorWord i = 30980368709 :=
    combine_cost anchorWord joined_14 span_cost_15 (by decide) (by decide)
  exact combine_cost anchorWord joined_15 span_cost_16 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 40520128548
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H2768
