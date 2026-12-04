import TerminalSpatialReplay.D9TerminalSpatialCheck3185A
import TerminalSpatialReplay.D9TerminalSpatialCheck3185B
import TerminalSpatialReplay.D9TerminalSpatialCheck3185C
import TerminalSpatialReplay.D9TerminalSpatialCheck3185D
import TerminalSpatialReplay.D9TerminalSpatialCheck3185E

/-! The complete spatial certificate for terminal height 3185. -/

namespace OppermannP2.D9Terminal.H3185

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 385
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 449
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 513
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 577
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 641
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 705
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 769
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 833
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 897
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 961
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 1025
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 1089
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1153
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  by_cases before13 : i < 1217
  · exact checkSpan_sound span_checked_13 (by omega) (by omega)
  by_cases before14 : i < 1281
  · exact checkSpan_sound span_checked_14 (by omega) (by omega)
  by_cases before15 : i < 1345
  · exact checkSpan_sound span_checked_15 (by omega) (by omega)
  by_cases before16 : i < 1409
  · exact checkSpan_sound span_checked_16 (by omega) (by omega)
  by_cases before17 : i < 1473
  · exact checkSpan_sound span_checked_17 (by omega) (by omega)
  by_cases before18 : i < 1537
  · exact checkSpan_sound span_checked_18 (by omega) (by omega)
  exact checkSpan_sound span_checked_19 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 321 1560, anchorWord i = 35838749101 := by
  have joined_1 : ∑ i∈Ico 321 449, anchorWord i = 625152537 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 321 513, anchorWord i = 968076359 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 321 577, anchorWord i = 1547851541 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 321 641, anchorWord i = 2330914791 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 321 705, anchorWord i = 3429083775 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 321 769, anchorWord i = 4943581427 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 321 833, anchorWord i = 7007286208 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 321 897, anchorWord i = 8977890787 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 321 961, anchorWord i = 10608072364 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 321 1025, anchorWord i = 12171210398 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 321 1089, anchorWord i = 13647183764 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 321 1153, anchorWord i = 14829872815 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  have joined_13 : ∑ i∈Ico 321 1217, anchorWord i = 15902351645 :=
    combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)
  have joined_14 : ∑ i∈Ico 321 1281, anchorWord i = 17161021232 :=
    combine_cost anchorWord joined_13 span_cost_14 (by decide) (by decide)
  have joined_15 : ∑ i∈Ico 321 1345, anchorWord i = 18736550980 :=
    combine_cost anchorWord joined_14 span_cost_15 (by decide) (by decide)
  have joined_16 : ∑ i∈Ico 321 1409, anchorWord i = 21015578965 :=
    combine_cost anchorWord joined_15 span_cost_16 (by decide) (by decide)
  have joined_17 : ∑ i∈Ico 321 1473, anchorWord i = 24305430062 :=
    combine_cost anchorWord joined_16 span_cost_17 (by decide) (by decide)
  have joined_18 : ∑ i∈Ico 321 1537, anchorWord i = 30613940758 :=
    combine_cost anchorWord joined_17 span_cost_18 (by decide) (by decide)
  exact combine_cost anchorWord joined_18 span_cost_19 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 35838749101
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H3185
