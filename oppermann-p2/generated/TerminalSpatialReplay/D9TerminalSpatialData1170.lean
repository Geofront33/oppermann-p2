import TerminalSpatialReplay.D9TerminalSpatialCheck1170A
import TerminalSpatialReplay.D9TerminalSpatialCheck1170B

/-! The complete spatial certificate for terminal height 1170. -/

namespace OppermannP2.D9Terminal.H1170

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 192
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 256
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 320
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 384
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 448
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 512
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  exact checkSpan_sound span_checked_6 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 128 547, anchorWord i = 44148923048 := by
  have joined_1 : ∑ i∈Ico 128 256, anchorWord i = 9634604946 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 128 320, anchorWord i = 18021343077 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 128 384, anchorWord i = 22532671383 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 128 448, anchorWord i = 27928806552 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 128 512, anchorWord i = 35077212687 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  exact combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 44148923048
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1170
