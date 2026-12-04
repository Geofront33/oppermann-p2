import TerminalSpatialReplay.D9TerminalSpatialCheck2677A
import TerminalSpatialReplay.D9TerminalSpatialCheck2677B
import TerminalSpatialReplay.D9TerminalSpatialCheck2677C
import TerminalSpatialReplay.D9TerminalSpatialCheck2677D
import TerminalSpatialReplay.D9TerminalSpatialCheck2677E

/-! The complete spatial certificate for terminal height 2677. -/

namespace OppermannP2.D9Terminal.H2677

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 334
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 398
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 462
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 526
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 590
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 654
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 718
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 782
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 846
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 910
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 974
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 1038
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1102
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  by_cases before13 : i < 1166
  · exact checkSpan_sound span_checked_13 (by omega) (by omega)
  by_cases before14 : i < 1230
  · exact checkSpan_sound span_checked_14 (by omega) (by omega)
  by_cases before15 : i < 1294
  · exact checkSpan_sound span_checked_15 (by omega) (by omega)
  exact checkSpan_sound span_checked_16 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 270 1306, anchorWord i = 41716903437 := by
  have joined_1 : ∑ i∈Ico 270 398, anchorWord i = 860269717 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 270 462, anchorWord i = 1448568607 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 270 526, anchorWord i = 2467557923 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 270 590, anchorWord i = 4007544636 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 270 654, anchorWord i = 6227405317 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 270 718, anchorWord i = 9255289357 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 270 782, anchorWord i = 11751923842 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 270 846, anchorWord i = 13974508035 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 270 910, anchorWord i = 16133608254 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 270 974, anchorWord i = 17869669014 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 270 1038, anchorWord i = 19745306452 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 270 1102, anchorWord i = 21526891335 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  have joined_13 : ∑ i∈Ico 270 1166, anchorWord i = 24495428317 :=
    combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)
  have joined_14 : ∑ i∈Ico 270 1230, anchorWord i = 28847215290 :=
    combine_cost anchorWord joined_13 span_cost_14 (by decide) (by decide)
  have joined_15 : ∑ i∈Ico 270 1294, anchorWord i = 37878297719 :=
    combine_cost anchorWord joined_14 span_cost_15 (by decide) (by decide)
  exact combine_cost anchorWord joined_15 span_cost_16 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 41716903437
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H2677
