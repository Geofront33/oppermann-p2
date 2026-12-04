import TerminalSpatialReplay.D9TerminalSpatialCheck3364A
import TerminalSpatialReplay.D9TerminalSpatialCheck3364B
import TerminalSpatialReplay.D9TerminalSpatialCheck3364C
import TerminalSpatialReplay.D9TerminalSpatialCheck3364D
import TerminalSpatialReplay.D9TerminalSpatialCheck3364E
import TerminalSpatialReplay.D9TerminalSpatialCheck3364F

/-! The complete spatial certificate for terminal height 3364. -/

namespace OppermannP2.D9Terminal.H3364

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 403
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 467
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 531
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 595
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 659
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 723
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 787
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 851
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 915
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 979
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 1043
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 1107
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1171
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  by_cases before13 : i < 1235
  · exact checkSpan_sound span_checked_13 (by omega) (by omega)
  by_cases before14 : i < 1299
  · exact checkSpan_sound span_checked_14 (by omega) (by omega)
  by_cases before15 : i < 1363
  · exact checkSpan_sound span_checked_15 (by omega) (by omega)
  by_cases before16 : i < 1427
  · exact checkSpan_sound span_checked_16 (by omega) (by omega)
  by_cases before17 : i < 1491
  · exact checkSpan_sound span_checked_17 (by omega) (by omega)
  by_cases before18 : i < 1555
  · exact checkSpan_sound span_checked_18 (by omega) (by omega)
  by_cases before19 : i < 1619
  · exact checkSpan_sound span_checked_19 (by omega) (by omega)
  exact checkSpan_sound span_checked_20 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 339 1649, anchorWord i = 34343533976 := by
  have joined_1 : ∑ i∈Ico 339 467, anchorWord i = 698479676 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 339 531, anchorWord i = 1016550071 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 339 595, anchorWord i = 1518765478 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 339 659, anchorWord i = 2201066569 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 339 723, anchorWord i = 3129656329 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 339 787, anchorWord i = 4356209921 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 339 851, anchorWord i = 6039707311 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 339 915, anchorWord i = 7878350588 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 339 979, anchorWord i = 9416725836 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 339 1043, anchorWord i = 10829127146 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 339 1107, anchorWord i = 12223266098 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 339 1171, anchorWord i = 13540993263 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  have joined_13 : ∑ i∈Ico 339 1235, anchorWord i = 14483324141 :=
    combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)
  have joined_14 : ∑ i∈Ico 339 1299, anchorWord i = 15488738953 :=
    combine_cost anchorWord joined_13 span_cost_14 (by decide) (by decide)
  have joined_15 : ∑ i∈Ico 339 1363, anchorWord i = 16482579706 :=
    combine_cost anchorWord joined_14 span_cost_15 (by decide) (by decide)
  have joined_16 : ∑ i∈Ico 339 1427, anchorWord i = 17926792385 :=
    combine_cost anchorWord joined_15 span_cost_16 (by decide) (by decide)
  have joined_17 : ∑ i∈Ico 339 1491, anchorWord i = 20037207300 :=
    combine_cost anchorWord joined_16 span_cost_17 (by decide) (by decide)
  have joined_18 : ∑ i∈Ico 339 1555, anchorWord i = 22991903474 :=
    combine_cost anchorWord joined_17 span_cost_18 (by decide) (by decide)
  have joined_19 : ∑ i∈Ico 339 1619, anchorWord i = 28395415950 :=
    combine_cost anchorWord joined_18 span_cost_19 (by decide) (by decide)
  exact combine_cost anchorWord joined_19 span_cost_20 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 34343533976
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H3364
