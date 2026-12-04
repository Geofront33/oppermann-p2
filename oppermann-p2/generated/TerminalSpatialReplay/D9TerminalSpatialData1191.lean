import TerminalSpatialReplay.D9TerminalSpatialCheck1191A
import TerminalSpatialReplay.D9TerminalSpatialCheck1191B

/-! The complete spatial certificate for terminal height 1191. -/

namespace OppermannP2.D9Terminal.H1191

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 195
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 259
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 323
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 387
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 451
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 515
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  exact checkSpan_sound span_checked_6 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 131 558, anchorWord i = 40963966724 := by
  have joined_1 : ∑ i∈Ico 131 259, anchorWord i = 7482754472 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 131 323, anchorWord i = 14602571883 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 131 387, anchorWord i = 19374850946 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 131 451, anchorWord i = 24479654575 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 131 515, anchorWord i = 31371845354 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  exact combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 40963966724
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1191
