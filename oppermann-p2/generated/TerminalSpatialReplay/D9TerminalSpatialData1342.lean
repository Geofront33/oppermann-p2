import TerminalSpatialReplay.D9TerminalSpatialCheck1342A
import TerminalSpatialReplay.D9TerminalSpatialCheck1342B

/-! The complete spatial certificate for terminal height 1342. -/

namespace OppermannP2.D9Terminal.H1342

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 198
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 262
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 326
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 390
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 454
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 518
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 582
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  exact checkSpan_sound span_checked_7 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 134 636, anchorWord i = 64948036984 := by
  have joined_1 : ∑ i∈Ico 134 262, anchorWord i = 6214461991 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 134 326, anchorWord i = 10853636032 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 134 390, anchorWord i = 18726689147 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 134 454, anchorWord i = 28398946052 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 134 518, anchorWord i = 35354853564 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 134 582, anchorWord i = 44459099778 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  exact combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 64948036984
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1342
