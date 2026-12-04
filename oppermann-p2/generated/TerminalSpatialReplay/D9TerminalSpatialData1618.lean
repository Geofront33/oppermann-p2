import TerminalSpatialReplay.D9TerminalSpatialCheck1618A
import TerminalSpatialReplay.D9TerminalSpatialCheck1618B
import TerminalSpatialReplay.D9TerminalSpatialCheck1618C

/-! The complete spatial certificate for terminal height 1618. -/

namespace OppermannP2.D9Terminal.H1618

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 225
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 289
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 353
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 417
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 481
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 545
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 609
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 673
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 737
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  exact checkSpan_sound span_checked_9 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 161 772, anchorWord i = 46883755033 := by
  have joined_1 : ∑ i∈Ico 161 289, anchorWord i = 1646541560 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 161 353, anchorWord i = 4026562424 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 161 417, anchorWord i = 8981427857 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 161 481, anchorWord i = 13637557598 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 161 545, anchorWord i = 17551533646 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 161 609, anchorWord i = 21331155283 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 161 673, anchorWord i = 27603638717 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 161 737, anchorWord i = 35749994204 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  exact combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 46883755033
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1618
