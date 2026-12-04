import TerminalSpatialReplay.D9TerminalSpatialCheck1721A
import TerminalSpatialReplay.D9TerminalSpatialCheck1721B
import TerminalSpatialReplay.D9TerminalSpatialCheck1721C

/-! The complete spatial certificate for terminal height 1721. -/

namespace OppermannP2.D9Terminal.H1721

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 237
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 301
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 365
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 429
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 493
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 557
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 621
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 685
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 749
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 813
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  exact checkSpan_sound span_checked_10 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 173 832, anchorWord i = 126474945589 := by
  have joined_1 : ∑ i∈Ico 173 301, anchorWord i = 6384752512 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 173 365, anchorWord i = 12544218469 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 173 429, anchorWord i = 23020620448 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 173 493, anchorWord i = 36706578491 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 173 557, anchorWord i = 49745790173 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 173 621, anchorWord i = 62498415468 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 173 685, anchorWord i = 70354985547 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 173 749, anchorWord i = 82313954754 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 173 813, anchorWord i = 107018344505 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  exact combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 126474945589
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1721
