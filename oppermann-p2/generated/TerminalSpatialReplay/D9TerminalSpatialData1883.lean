import TerminalSpatialReplay.D9TerminalSpatialCheck1883A
import TerminalSpatialReplay.D9TerminalSpatialCheck1883B
import TerminalSpatialReplay.D9TerminalSpatialCheck1883C

/-! The complete spatial certificate for terminal height 1883. -/

namespace OppermannP2.D9Terminal.H1883

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 254
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 318
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 382
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 446
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 510
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 574
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 638
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 702
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 766
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 830
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 894
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  exact checkSpan_sound span_checked_11 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 190 909, anchorWord i = 55760046385 := by
  have joined_1 : ∑ i∈Ico 190 318, anchorWord i = 2007668474 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 190 382, anchorWord i = 4276864616 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 190 446, anchorWord i = 8271697267 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 190 510, anchorWord i = 14192164737 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 190 574, anchorWord i = 19093748716 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 190 638, anchorWord i = 23499805754 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 190 702, anchorWord i = 26894168865 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 190 766, anchorWord i = 30732511030 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 190 830, anchorWord i = 36954170041 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 190 894, anchorWord i = 49377793837 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  exact combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 55760046385
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1883
