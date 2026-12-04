import TerminalSpatialReplay.D9TerminalSpatialCheck3128A
import TerminalSpatialReplay.D9TerminalSpatialCheck3128B
import TerminalSpatialReplay.D9TerminalSpatialCheck3128C
import TerminalSpatialReplay.D9TerminalSpatialCheck3128D
import TerminalSpatialReplay.D9TerminalSpatialCheck3128E

/-! The complete spatial certificate for terminal height 3128. -/

namespace OppermannP2.D9Terminal.H3128

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 380
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 444
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 508
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 572
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 636
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 700
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 764
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 828
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 892
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 956
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 1020
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 1084
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1148
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  by_cases before13 : i < 1212
  · exact checkSpan_sound span_checked_13 (by omega) (by omega)
  by_cases before14 : i < 1276
  · exact checkSpan_sound span_checked_14 (by omega) (by omega)
  by_cases before15 : i < 1340
  · exact checkSpan_sound span_checked_15 (by omega) (by omega)
  by_cases before16 : i < 1404
  · exact checkSpan_sound span_checked_16 (by omega) (by omega)
  by_cases before17 : i < 1468
  · exact checkSpan_sound span_checked_17 (by omega) (by omega)
  exact checkSpan_sound span_checked_18 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 316 1531, anchorWord i = 36660462612 := by
  have joined_1 : ∑ i∈Ico 316 444, anchorWord i = 734584452 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 316 508, anchorWord i = 1125813163 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 316 572, anchorWord i = 1777727436 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 316 636, anchorWord i = 2659660561 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 316 700, anchorWord i = 3855528474 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 316 764, anchorWord i = 5529411229 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 316 828, anchorWord i = 7718302030 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 316 892, anchorWord i = 9756870625 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 316 956, anchorWord i = 11459541338 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 316 1020, anchorWord i = 13045917641 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 316 1084, anchorWord i = 14569001120 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 316 1148, anchorWord i = 15697313223 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  have joined_13 : ∑ i∈Ico 316 1212, anchorWord i = 17080203590 :=
    combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)
  have joined_14 : ∑ i∈Ico 316 1276, anchorWord i = 18340540109 :=
    combine_cost anchorWord joined_13 span_cost_14 (by decide) (by decide)
  have joined_15 : ∑ i∈Ico 316 1340, anchorWord i = 20182161337 :=
    combine_cost anchorWord joined_14 span_cost_15 (by decide) (by decide)
  have joined_16 : ∑ i∈Ico 316 1404, anchorWord i = 22807840036 :=
    combine_cost anchorWord joined_15 span_cost_16 (by decide) (by decide)
  have joined_17 : ∑ i∈Ico 316 1468, anchorWord i = 26904088606 :=
    combine_cost anchorWord joined_16 span_cost_17 (by decide) (by decide)
  exact combine_cost anchorWord joined_17 span_cost_18 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 36660462612
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H3128
