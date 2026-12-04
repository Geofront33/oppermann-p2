import TerminalSpatialReplay.D9TerminalSpatialCheck1259A
import TerminalSpatialReplay.D9TerminalSpatialCheck1259B

/-! The complete spatial certificate for terminal height 1259. -/

namespace OppermannP2.D9Terminal.H1259

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 202
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 266
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 330
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 394
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 458
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 522
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 586
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  exact checkSpan_sound span_checked_7 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 138 591, anchorWord i = 39175869961 := by
  have joined_1 : ∑ i∈Ico 138 266, anchorWord i = 6409386232 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 138 330, anchorWord i = 12122784079 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 138 394, anchorWord i = 17847032362 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 138 458, anchorWord i = 23439590940 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 138 522, anchorWord i = 27336979911 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 138 586, anchorWord i = 37659132982 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  exact combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 39175869961
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1259
