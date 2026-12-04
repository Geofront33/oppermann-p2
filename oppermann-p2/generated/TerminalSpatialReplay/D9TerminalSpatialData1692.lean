import TerminalSpatialReplay.D9TerminalSpatialCheck1692A
import TerminalSpatialReplay.D9TerminalSpatialCheck1692B
import TerminalSpatialReplay.D9TerminalSpatialCheck1692C

/-! The complete spatial certificate for terminal height 1692. -/

namespace OppermannP2.D9Terminal.H1692

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 232
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 296
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 360
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 424
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 488
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 552
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 616
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 680
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 744
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  exact checkSpan_sound span_checked_9 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 168 807, anchorWord i = 31286320684 := by
  have joined_1 : ∑ i∈Ico 168 296, anchorWord i = 979571663 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 168 360, anchorWord i = 2211041258 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 168 424, anchorWord i = 4781798679 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 168 488, anchorWord i = 7594540405 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 168 552, anchorWord i = 9971227826 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 168 616, anchorWord i = 12306108523 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 168 680, anchorWord i = 15922261437 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 168 744, anchorWord i = 20717098542 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  exact combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 31286320684
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1692
