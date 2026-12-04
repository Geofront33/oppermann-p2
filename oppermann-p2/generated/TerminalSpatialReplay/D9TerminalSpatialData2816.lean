import TerminalSpatialReplay.D9TerminalSpatialCheck2816A
import TerminalSpatialReplay.D9TerminalSpatialCheck2816B
import TerminalSpatialReplay.D9TerminalSpatialCheck2816C
import TerminalSpatialReplay.D9TerminalSpatialCheck2816D
import TerminalSpatialReplay.D9TerminalSpatialCheck2816E

/-! The complete spatial certificate for terminal height 2816. -/

namespace OppermannP2.D9Terminal.H2816

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 348
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 412
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 476
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 540
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 604
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 668
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 732
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 796
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 860
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 924
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 988
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 1052
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1116
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  by_cases before13 : i < 1180
  · exact checkSpan_sound span_checked_13 (by omega) (by omega)
  by_cases before14 : i < 1244
  · exact checkSpan_sound span_checked_14 (by omega) (by omega)
  by_cases before15 : i < 1308
  · exact checkSpan_sound span_checked_15 (by omega) (by omega)
  by_cases before16 : i < 1372
  · exact checkSpan_sound span_checked_16 (by omega) (by omega)
  exact checkSpan_sound span_checked_17 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 284 1375, anchorWord i = 39888157727 := by
  have joined_1 : ∑ i∈Ico 284 412, anchorWord i = 844823391 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 284 476, anchorWord i = 1386798664 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 284 540, anchorWord i = 2274921476 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 284 604, anchorWord i = 3528099024 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 284 668, anchorWord i = 5371438864 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 284 732, anchorWord i = 7912003174 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 284 796, anchorWord i = 10468645095 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 284 860, anchorWord i = 12550015334 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 284 924, anchorWord i = 14526974521 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 284 988, anchorWord i = 16379936518 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 284 1052, anchorWord i = 17652208071 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 284 1116, anchorWord i = 19449610500 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  have joined_13 : ∑ i∈Ico 284 1180, anchorWord i = 21230374168 :=
    combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)
  have joined_14 : ∑ i∈Ico 284 1244, anchorWord i = 24150552997 :=
    combine_cost anchorWord joined_13 span_cost_14 (by decide) (by decide)
  have joined_15 : ∑ i∈Ico 284 1308, anchorWord i = 28578256966 :=
    combine_cost anchorWord joined_14 span_cost_15 (by decide) (by decide)
  have joined_16 : ∑ i∈Ico 284 1372, anchorWord i = 38871233146 :=
    combine_cost anchorWord joined_15 span_cost_16 (by decide) (by decide)
  exact combine_cost anchorWord joined_16 span_cost_17 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 39888157727
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H2816
