import TerminalSpatialReplay.D9TerminalSpatialCheck1515A
import TerminalSpatialReplay.D9TerminalSpatialCheck1515B
import TerminalSpatialReplay.D9TerminalSpatialCheck1515C

/-! The complete spatial certificate for terminal height 1515. -/

namespace OppermannP2.D9Terminal.H1515

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 217
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 281
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 345
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 409
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 473
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 537
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 601
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 665
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  exact checkSpan_sound span_checked_8 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 153 729, anchorWord i = 96386568731 := by
  have joined_1 : ∑ i∈Ico 153 281, anchorWord i = 4229570516 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 153 345, anchorWord i = 10487433653 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 153 409, anchorWord i = 20937005512 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 153 473, anchorWord i = 28644777155 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 153 537, anchorWord i = 35249308017 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 153 601, anchorWord i = 45852688685 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 153 665, anchorWord i = 60693417981 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  exact combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 96386568731
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1515
