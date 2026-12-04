import TerminalSpatialReplay.D9TerminalSpatialCheck1290A
import TerminalSpatialReplay.D9TerminalSpatialCheck1290B

/-! The complete spatial certificate for terminal height 1290. -/

namespace OppermannP2.D9Terminal.H1290

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 193
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 257
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 321
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 385
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 449
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 513
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 577
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  exact checkSpan_sound span_checked_7 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 129 612, anchorWord i = 70272459401 := by
  have joined_1 : ∑ i∈Ico 129 257, anchorWord i = 5890585546 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 129 321, anchorWord i = 13718914584 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 129 385, anchorWord i = 21578237930 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 129 449, anchorWord i = 27874164745 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 129 513, anchorWord i = 37436646907 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 129 577, anchorWord i = 53710023259 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  exact combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 70272459401
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1290
