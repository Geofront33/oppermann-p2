import TerminalSpatialReplay.D9TerminalSpatialCheck1573A
import TerminalSpatialReplay.D9TerminalSpatialCheck1573B
import TerminalSpatialReplay.D9TerminalSpatialCheck1573C

/-! The complete spatial certificate for terminal height 1573. -/

namespace OppermannP2.D9Terminal.H1573

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 221
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 285
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 349
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 413
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 477
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 541
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 605
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 669
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 733
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  exact checkSpan_sound span_checked_9 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 157 750, anchorWord i = 75030508355 := by
  have joined_1 : ∑ i∈Ico 157 285, anchorWord i = 2416910430 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 157 349, anchorWord i = 6482627596 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 157 413, anchorWord i = 13731548633 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 157 477, anchorWord i = 20314042831 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 157 541, anchorWord i = 25304779762 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 157 605, anchorWord i = 32140652779 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 157 669, anchorWord i = 43314299869 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 157 733, anchorWord i = 62544383554 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  exact combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 75030508355
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1573
