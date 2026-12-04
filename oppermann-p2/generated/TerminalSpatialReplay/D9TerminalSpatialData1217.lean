import TerminalSpatialReplay.D9TerminalSpatialCheck1217A
import TerminalSpatialReplay.D9TerminalSpatialCheck1217B

/-! The complete spatial certificate for terminal height 1217. -/

namespace OppermannP2.D9Terminal.H1217

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 197
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 261
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 325
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 389
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 453
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 517
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  exact checkSpan_sound span_checked_6 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 133 571, anchorWord i = 43218658029 := by
  have joined_1 : ∑ i∈Ico 133 261, anchorWord i = 7333172109 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 133 325, anchorWord i = 14788579480 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 133 389, anchorWord i = 20603701873 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 133 453, anchorWord i = 26413519066 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 133 517, anchorWord i = 32576983987 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  exact combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 43218658029
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1217
