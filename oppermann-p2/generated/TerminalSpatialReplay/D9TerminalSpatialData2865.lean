import TerminalSpatialReplay.D9TerminalSpatialCheck2865A
import TerminalSpatialReplay.D9TerminalSpatialCheck2865B
import TerminalSpatialReplay.D9TerminalSpatialCheck2865C
import TerminalSpatialReplay.D9TerminalSpatialCheck2865D
import TerminalSpatialReplay.D9TerminalSpatialCheck2865E

/-! The complete spatial certificate for terminal height 2865. -/

namespace OppermannP2.D9Terminal.H2865

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 353
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 417
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 481
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 545
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 609
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 673
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 737
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 801
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 865
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 929
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 993
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 1057
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1121
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  by_cases before13 : i < 1185
  · exact checkSpan_sound span_checked_13 (by omega) (by omega)
  by_cases before14 : i < 1249
  · exact checkSpan_sound span_checked_14 (by omega) (by omega)
  by_cases before15 : i < 1313
  · exact checkSpan_sound span_checked_15 (by omega) (by omega)
  by_cases before16 : i < 1377
  · exact checkSpan_sound span_checked_16 (by omega) (by omega)
  exact checkSpan_sound span_checked_17 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 289 1400, anchorWord i = 38637071247 := by
  have joined_1 : ∑ i∈Ico 289 417, anchorWord i = 778995493 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 289 481, anchorWord i = 1241088769 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 289 545, anchorWord i = 2053257570 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 289 609, anchorWord i = 3190532110 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 289 673, anchorWord i = 4896082327 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 289 737, anchorWord i = 7230830210 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 289 801, anchorWord i = 9745413241 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 289 865, anchorWord i = 11735710720 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 289 929, anchorWord i = 13651715782 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 289 993, anchorWord i = 15472956753 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 289 1057, anchorWord i = 16737597040 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 289 1121, anchorWord i = 18248415335 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  have joined_13 : ∑ i∈Ico 289 1185, anchorWord i = 19629799488 :=
    combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)
  have joined_14 : ∑ i∈Ico 289 1249, anchorWord i = 22237676094 :=
    combine_cost anchorWord joined_13 span_cost_14 (by decide) (by decide)
  have joined_15 : ∑ i∈Ico 289 1313, anchorWord i = 25901654781 :=
    combine_cost anchorWord joined_14 span_cost_15 (by decide) (by decide)
  have joined_16 : ∑ i∈Ico 289 1377, anchorWord i = 32943910550 :=
    combine_cost anchorWord joined_15 span_cost_16 (by decide) (by decide)
  exact combine_cost anchorWord joined_16 span_cost_17 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 38637071247
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H2865
