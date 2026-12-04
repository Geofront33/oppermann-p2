import TerminalSpatialReplay.D9TerminalSpatialCheck1313A
import TerminalSpatialReplay.D9TerminalSpatialCheck1313B

/-! The complete spatial certificate for terminal height 1313. -/

namespace OppermannP2.D9Terminal.H1313

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 196
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 260
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 324
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 388
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 452
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 516
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 580
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  exact checkSpan_sound span_checked_7 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 132 628, anchorWord i = 73779986963 := by
  have joined_1 : ∑ i∈Ico 132 260, anchorWord i = 6289796069 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 132 324, anchorWord i = 12581719637 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 132 388, anchorWord i = 20405905562 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 132 452, anchorWord i = 26003899531 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 132 516, anchorWord i = 35163476350 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 132 580, anchorWord i = 48274744259 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  exact combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 73779986963
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1313
