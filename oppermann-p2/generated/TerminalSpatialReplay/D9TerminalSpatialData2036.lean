import TerminalSpatialReplay.D9TerminalSpatialCheck2036A
import TerminalSpatialReplay.D9TerminalSpatialCheck2036B
import TerminalSpatialReplay.D9TerminalSpatialCheck2036C
import TerminalSpatialReplay.D9TerminalSpatialCheck2036D

/-! The complete spatial certificate for terminal height 2036. -/

namespace OppermannP2.D9Terminal.H2036

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 269
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 333
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 397
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 461
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 525
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 589
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 653
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 717
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 781
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 845
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 909
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 973
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  exact checkSpan_sound span_checked_12 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 205 985, anchorWord i = 51702236852 := by
  have joined_1 : ∑ i∈Ico 205 333, anchorWord i = 1595532533 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 205 397, anchorWord i = 3325639435 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 205 461, anchorWord i = 6185532556 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 205 525, anchorWord i = 10828967251 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 205 589, anchorWord i = 15538588449 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 205 653, anchorWord i = 19395258540 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 205 717, anchorWord i = 23143952415 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 205 781, anchorWord i = 25967702878 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 205 845, anchorWord i = 29164929772 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 205 909, anchorWord i = 35027632574 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 205 973, anchorWord i = 47001626045 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  exact combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 51702236852
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H2036
