import TerminalSpatialReplay.D9TerminalSpatialCheck1696A
import TerminalSpatialReplay.D9TerminalSpatialCheck1696B
import TerminalSpatialReplay.D9TerminalSpatialCheck1696C

/-! The complete spatial certificate for terminal height 1696. -/

namespace OppermannP2.D9Terminal.H1696

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 235
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 299
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 363
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 427
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 491
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 555
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 619
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 683
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 747
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 811
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  exact checkSpan_sound span_checked_10 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 171 819, anchorWord i = 143175369746 := by
  have joined_1 : ∑ i∈Ico 171 299, anchorWord i = 8047490944 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 171 363, anchorWord i = 15846606265 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 171 427, anchorWord i = 29188723037 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 171 491, anchorWord i = 45542997956 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 171 555, anchorWord i = 60659090180 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 171 619, anchorWord i = 75552874635 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 171 683, anchorWord i = 83731821432 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 171 747, anchorWord i = 99564035975 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 171 811, anchorWord i = 132997394658 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  exact combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 143175369746
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1696
