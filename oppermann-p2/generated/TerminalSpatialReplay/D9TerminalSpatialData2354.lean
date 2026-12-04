import TerminalSpatialReplay.D9TerminalSpatialCheck2354A
import TerminalSpatialReplay.D9TerminalSpatialCheck2354B
import TerminalSpatialReplay.D9TerminalSpatialCheck2354C
import TerminalSpatialReplay.D9TerminalSpatialCheck2354D

/-! The complete spatial certificate for terminal height 2354. -/

namespace OppermannP2.D9Terminal.H2354

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 301
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 365
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 429
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 493
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 557
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 621
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 685
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 749
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 813
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 877
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 941
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 1005
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1069
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  by_cases before13 : i < 1133
  · exact checkSpan_sound span_checked_13 (by omega) (by omega)
  exact checkSpan_sound span_checked_14 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 237 1144, anchorWord i = 46144722446 := by
  have joined_1 : ∑ i∈Ico 237 365, anchorWord i = 1141260168 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 237 429, anchorWord i = 2135531279 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 237 493, anchorWord i = 3769904960 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 237 557, anchorWord i = 6375658303 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 237 621, anchorWord i = 10190462115 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 237 685, anchorWord i = 13617397320 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 237 749, anchorWord i = 16502547963 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 237 813, anchorWord i = 19231392934 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 237 877, anchorWord i = 21252146143 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 237 941, anchorWord i = 23553973724 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 237 1005, anchorWord i = 26669408230 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 237 1069, anchorWord i = 31708567618 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  have joined_13 : ∑ i∈Ico 237 1133, anchorWord i = 42230724319 :=
    combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)
  exact combine_cost anchorWord joined_13 span_cost_14 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 46144722446
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H2354
