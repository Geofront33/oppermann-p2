import TerminalSpatialReplay.D9TerminalSpatialCheck1956A
import TerminalSpatialReplay.D9TerminalSpatialCheck1956B
import TerminalSpatialReplay.D9TerminalSpatialCheck1956C

/-! The complete spatial certificate for terminal height 1956. -/

namespace OppermannP2.D9Terminal.H1956

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 261
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 325
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 389
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 453
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 517
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 581
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 645
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 709
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 773
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 837
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 901
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  exact checkSpan_sound span_checked_11 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 197 945, anchorWord i = 53081908285 := by
  have joined_1 : ∑ i∈Ico 197 325, anchorWord i = 1776747190 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 197 389, anchorWord i = 3758451510 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 197 453, anchorWord i = 7101988920 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 197 517, anchorWord i = 12506778549 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 197 581, anchorWord i = 17200918806 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 197 645, anchorWord i = 21386232606 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 197 709, anchorWord i = 24832287151 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 197 773, anchorWord i = 27836931101 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 197 837, anchorWord i = 32332852435 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 197 901, anchorWord i = 40520743907 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  exact combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 53081908285
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1956
