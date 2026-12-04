import TerminalSpatialReplay.D9TerminalSpatialCheck1168A
import TerminalSpatialReplay.D9TerminalSpatialCheck1168B

/-! The complete spatial certificate for terminal height 1168. -/

namespace OppermannP2.D9Terminal.H1168

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 191
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 255
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 319
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 383
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 447
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 511
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  exact checkSpan_sound span_checked_6 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 127 547, anchorWord i = 44904173385 := by
  have joined_1 : ∑ i∈Ico 127 255, anchorWord i = 9500828779 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 127 319, anchorWord i = 18990078059 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 127 383, anchorWord i = 23348182173 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 127 447, anchorWord i = 28509452849 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 127 511, anchorWord i = 36149779497 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  exact combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 44904173385
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1168
