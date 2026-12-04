import TerminalSpatialReplay.D9TerminalSpatialCheck2548A
import TerminalSpatialReplay.D9TerminalSpatialCheck2548B
import TerminalSpatialReplay.D9TerminalSpatialCheck2548C
import TerminalSpatialReplay.D9TerminalSpatialCheck2548D

/-! The complete spatial certificate for terminal height 2548. -/

namespace OppermannP2.D9Terminal.H2548

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 321
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 385
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 449
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 513
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 577
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 641
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 705
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 769
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 833
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 897
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 961
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 1025
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1089
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  by_cases before13 : i < 1153
  · exact checkSpan_sound span_checked_13 (by omega) (by omega)
  by_cases before14 : i < 1217
  · exact checkSpan_sound span_checked_14 (by omega) (by omega)
  exact checkSpan_sound span_checked_15 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 257 1241, anchorWord i = 42857658448 := by
  have joined_1 : ∑ i∈Ico 257 385, anchorWord i = 1004241212 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 257 449, anchorWord i = 1724506699 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 257 513, anchorWord i = 2995584243 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 257 577, anchorWord i = 4799754397 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 257 641, anchorWord i = 7641592530 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 257 705, anchorWord i = 10847686787 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 257 769, anchorWord i = 13375125131 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 257 833, anchorWord i = 15843103422 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 257 897, anchorWord i = 18159977038 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 257 961, anchorWord i = 19672934564 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 257 1025, anchorWord i = 21492977881 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 257 1089, anchorWord i = 24231539146 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  have joined_13 : ∑ i∈Ico 257 1153, anchorWord i = 28358277195 :=
    combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)
  have joined_14 : ∑ i∈Ico 257 1217, anchorWord i = 36240556192 :=
    combine_cost anchorWord joined_13 span_cost_14 (by decide) (by decide)
  exact combine_cost anchorWord joined_14 span_cost_15 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 42857658448
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H2548
