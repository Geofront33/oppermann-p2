import TerminalSpatialReplay.D9TerminalSpatialCheck1648A
import TerminalSpatialReplay.D9TerminalSpatialCheck1648B
import TerminalSpatialReplay.D9TerminalSpatialCheck1648C

/-! The complete spatial certificate for terminal height 1648. -/

namespace OppermannP2.D9Terminal.H1648

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 230
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 294
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 358
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 422
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 486
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 550
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 614
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 678
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 742
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  exact checkSpan_sound span_checked_9 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 166 795, anchorWord i = 186155045683 := by
  have joined_1 : ∑ i∈Ico 166 294, anchorWord i = 11894386475 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 166 358, anchorWord i = 23091539001 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 166 422, anchorWord i = 43894240694 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 166 486, anchorWord i = 66074222939 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 166 550, anchorWord i = 87427235404 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 166 614, anchorWord i = 104884623823 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 166 678, anchorWord i = 116176911796 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 166 742, anchorWord i = 143231332571 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  exact combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 186155045683
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1648
