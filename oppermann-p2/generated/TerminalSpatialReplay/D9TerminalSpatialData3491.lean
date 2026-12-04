import TerminalSpatialReplay.D9TerminalSpatialCheck3491A
import TerminalSpatialReplay.D9TerminalSpatialCheck3491B
import TerminalSpatialReplay.D9TerminalSpatialCheck3491C
import TerminalSpatialReplay.D9TerminalSpatialCheck3491D
import TerminalSpatialReplay.D9TerminalSpatialCheck3491E
import TerminalSpatialReplay.D9TerminalSpatialCheck3491F

/-! The complete spatial certificate for terminal height 3491. -/

namespace OppermannP2.D9Terminal.H3491

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 416
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 480
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 544
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 608
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 672
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 736
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 800
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 864
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 928
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 992
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 1056
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 1120
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1184
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  by_cases before13 : i < 1248
  · exact checkSpan_sound span_checked_13 (by omega) (by omega)
  by_cases before14 : i < 1312
  · exact checkSpan_sound span_checked_14 (by omega) (by omega)
  by_cases before15 : i < 1376
  · exact checkSpan_sound span_checked_15 (by omega) (by omega)
  by_cases before16 : i < 1440
  · exact checkSpan_sound span_checked_16 (by omega) (by omega)
  by_cases before17 : i < 1504
  · exact checkSpan_sound span_checked_17 (by omega) (by omega)
  by_cases before18 : i < 1568
  · exact checkSpan_sound span_checked_18 (by omega) (by omega)
  by_cases before19 : i < 1632
  · exact checkSpan_sound span_checked_19 (by omega) (by omega)
  by_cases before20 : i < 1696
  · exact checkSpan_sound span_checked_20 (by omega) (by omega)
  exact checkSpan_sound span_checked_21 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 352 1713, anchorWord i = 32889660300 := by
  have joined_1 : ∑ i∈Ico 352 480, anchorWord i = 549516688 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 352 544, anchorWord i = 834167666 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 352 608, anchorWord i = 1231093987 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 352 672, anchorWord i = 1814694410 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 352 736, anchorWord i = 2595888010 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 352 800, anchorWord i = 3630938510 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 352 864, anchorWord i = 5059253354 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 352 928, anchorWord i = 6803325968 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 352 992, anchorWord i = 8357449407 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 352 1056, anchorWord i = 9709139400 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 352 1120, anchorWord i = 10987902997 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 352 1184, anchorWord i = 12230540739 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  have joined_13 : ∑ i∈Ico 352 1248, anchorWord i = 13356406767 :=
    combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)
  have joined_14 : ∑ i∈Ico 352 1312, anchorWord i = 14148630486 :=
    combine_cost anchorWord joined_13 span_cost_14 (by decide) (by decide)
  have joined_15 : ∑ i∈Ico 352 1376, anchorWord i = 15140660175 :=
    combine_cost anchorWord joined_14 span_cost_15 (by decide) (by decide)
  have joined_16 : ∑ i∈Ico 352 1440, anchorWord i = 16081822631 :=
    combine_cost anchorWord joined_15 span_cost_16 (by decide) (by decide)
  have joined_17 : ∑ i∈Ico 352 1504, anchorWord i = 17752284442 :=
    combine_cost anchorWord joined_16 span_cost_17 (by decide) (by decide)
  have joined_18 : ∑ i∈Ico 352 1568, anchorWord i = 19880504324 :=
    combine_cost anchorWord joined_17 span_cost_18 (by decide) (by decide)
  have joined_19 : ∑ i∈Ico 352 1632, anchorWord i = 22966900959 :=
    combine_cost anchorWord joined_18 span_cost_19 (by decide) (by decide)
  have joined_20 : ∑ i∈Ico 352 1696, anchorWord i = 29283188055 :=
    combine_cost anchorWord joined_19 span_cost_20 (by decide) (by decide)
  exact combine_cost anchorWord joined_20 span_cost_21 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 32889660300
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H3491
