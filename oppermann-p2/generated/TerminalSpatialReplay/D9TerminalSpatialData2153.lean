import TerminalSpatialReplay.D9TerminalSpatialCheck2153A
import TerminalSpatialReplay.D9TerminalSpatialCheck2153B
import TerminalSpatialReplay.D9TerminalSpatialCheck2153C
import TerminalSpatialReplay.D9TerminalSpatialCheck2153D

/-! The complete spatial certificate for terminal height 2153. -/

namespace OppermannP2.D9Terminal.H2153

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 281
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 345
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 409
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 473
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 537
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 601
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 665
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 729
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 793
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 857
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 921
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 985
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  exact checkSpan_sound span_checked_12 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 217 1044, anchorWord i = 49541570443 := by
  have joined_1 : ∑ i∈Ico 217 345, anchorWord i = 1352544054 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 217 409, anchorWord i = 2780769233 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 217 473, anchorWord i = 5051333686 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 217 537, anchorWord i = 8826553645 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 217 601, anchorWord i = 13370361016 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 217 665, anchorWord i = 16947428491 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 217 729, anchorWord i = 20290779768 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 217 793, anchorWord i = 22776147625 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 217 857, anchorWord i = 25346037375 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 217 921, anchorWord i = 29101755789 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 217 985, anchorWord i = 35471659601 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  exact combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 49541570443
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H2153
