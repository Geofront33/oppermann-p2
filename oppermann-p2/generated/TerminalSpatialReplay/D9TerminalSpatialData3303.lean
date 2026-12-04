import TerminalSpatialReplay.D9TerminalSpatialCheck3303A
import TerminalSpatialReplay.D9TerminalSpatialCheck3303B
import TerminalSpatialReplay.D9TerminalSpatialCheck3303C
import TerminalSpatialReplay.D9TerminalSpatialCheck3303D
import TerminalSpatialReplay.D9TerminalSpatialCheck3303E
import TerminalSpatialReplay.D9TerminalSpatialCheck3303F

/-! The complete spatial certificate for terminal height 3303. -/

namespace OppermannP2.D9Terminal.H3303

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 397
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 461
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 525
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 589
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 653
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 717
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 781
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 845
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 909
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 973
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 1037
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 1101
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1165
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  by_cases before13 : i < 1229
  · exact checkSpan_sound span_checked_13 (by omega) (by omega)
  by_cases before14 : i < 1293
  · exact checkSpan_sound span_checked_14 (by omega) (by omega)
  by_cases before15 : i < 1357
  · exact checkSpan_sound span_checked_15 (by omega) (by omega)
  by_cases before16 : i < 1421
  · exact checkSpan_sound span_checked_16 (by omega) (by omega)
  by_cases before17 : i < 1485
  · exact checkSpan_sound span_checked_17 (by omega) (by omega)
  by_cases before18 : i < 1549
  · exact checkSpan_sound span_checked_18 (by omega) (by omega)
  by_cases before19 : i < 1613
  · exact checkSpan_sound span_checked_19 (by omega) (by omega)
  exact checkSpan_sound span_checked_20 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 333 1619, anchorWord i = 34957621008 := by
  have joined_1 : ∑ i∈Ico 333 461, anchorWord i = 619233644 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 333 525, anchorWord i = 899209357 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 333 589, anchorWord i = 1397213118 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 333 653, anchorWord i = 2110473321 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 333 717, anchorWord i = 3057231538 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 333 781, anchorWord i = 4349604207 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 333 845, anchorWord i = 6158214756 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 333 909, anchorWord i = 8101800963 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 333 973, anchorWord i = 9627903469 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 333 1037, anchorWord i = 11087869279 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 333 1101, anchorWord i = 12502173591 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 333 1165, anchorWord i = 13832184759 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  have joined_13 : ∑ i∈Ico 333 1229, anchorWord i = 14667034291 :=
    combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)
  have joined_14 : ∑ i∈Ico 333 1293, anchorWord i = 16059463128 :=
    combine_cost anchorWord joined_13 span_cost_14 (by decide) (by decide)
  have joined_15 : ∑ i∈Ico 333 1357, anchorWord i = 17202677023 :=
    combine_cost anchorWord joined_14 span_cost_15 (by decide) (by decide)
  have joined_16 : ∑ i∈Ico 333 1421, anchorWord i = 18984423589 :=
    combine_cost anchorWord joined_15 span_cost_16 (by decide) (by decide)
  have joined_17 : ∑ i∈Ico 333 1485, anchorWord i = 21377503965 :=
    combine_cost anchorWord joined_16 span_cost_17 (by decide) (by decide)
  have joined_18 : ∑ i∈Ico 333 1549, anchorWord i = 24999740287 :=
    combine_cost anchorWord joined_17 span_cost_18 (by decide) (by decide)
  have joined_19 : ∑ i∈Ico 333 1613, anchorWord i = 33362945159 :=
    combine_cost anchorWord joined_18 span_cost_19 (by decide) (by decide)
  exact combine_cost anchorWord joined_19 span_cost_20 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 34957621008
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H3303
