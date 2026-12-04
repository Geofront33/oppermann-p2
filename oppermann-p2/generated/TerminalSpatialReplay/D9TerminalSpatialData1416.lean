import TerminalSpatialReplay.D9TerminalSpatialCheck1416A
import TerminalSpatialReplay.D9TerminalSpatialCheck1416B
import TerminalSpatialReplay.D9TerminalSpatialCheck1416C

/-! The complete spatial certificate for terminal height 1416. -/

namespace OppermannP2.D9Terminal.H1416

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 207
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 271
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 335
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 399
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 463
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 527
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 591
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 655
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  exact checkSpan_sound span_checked_8 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 143 679, anchorWord i = 96295924254 := by
  have joined_1 : ∑ i∈Ico 143 271, anchorWord i = 6172738612 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 143 335, anchorWord i = 14500176277 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 143 399, anchorWord i = 28933870406 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 143 463, anchorWord i = 42885586118 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 143 527, anchorWord i = 52819356373 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 143 591, anchorWord i = 58144801996 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 143 655, anchorWord i = 76928863519 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  exact combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 96295924254
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1416
