import TerminalSpatialReplay.D9TerminalSpatialCheck2093A
import TerminalSpatialReplay.D9TerminalSpatialCheck2093B
import TerminalSpatialReplay.D9TerminalSpatialCheck2093C
import TerminalSpatialReplay.D9TerminalSpatialCheck2093D

/-! The complete spatial certificate for terminal height 2093. -/

namespace OppermannP2.D9Terminal.H2093

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 275
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 339
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 403
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 467
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 531
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 595
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 659
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 723
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 787
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 851
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 915
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 979
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  exact checkSpan_sound span_checked_12 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 211 1014, anchorWord i = 51237992990 := by
  have joined_1 : ∑ i∈Ico 211 339, anchorWord i = 1459502391 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 211 403, anchorWord i = 3042030539 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 211 467, anchorWord i = 5621307332 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 211 531, anchorWord i = 9821340618 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 211 595, anchorWord i = 14515422441 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 211 659, anchorWord i = 18321560163 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 211 723, anchorWord i = 21818196353 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 211 787, anchorWord i = 24404996776 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 211 851, anchorWord i = 27554048175 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 211 915, anchorWord i = 32260173988 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 211 979, anchorWord i = 40753531952 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  exact combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 51237992990
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H2093
