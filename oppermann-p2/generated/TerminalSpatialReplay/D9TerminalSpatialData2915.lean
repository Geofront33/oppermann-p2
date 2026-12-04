import TerminalSpatialReplay.D9TerminalSpatialCheck2915A
import TerminalSpatialReplay.D9TerminalSpatialCheck2915B
import TerminalSpatialReplay.D9TerminalSpatialCheck2915C
import TerminalSpatialReplay.D9TerminalSpatialCheck2915D
import TerminalSpatialReplay.D9TerminalSpatialCheck2915E

/-! The complete spatial certificate for terminal height 2915. -/

namespace OppermannP2.D9Terminal.H2915

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 358
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 422
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 486
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 550
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 614
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 678
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 742
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 806
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 870
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 934
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 998
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 1062
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1126
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  by_cases before13 : i < 1190
  · exact checkSpan_sound span_checked_13 (by omega) (by omega)
  by_cases before14 : i < 1254
  · exact checkSpan_sound span_checked_14 (by omega) (by omega)
  by_cases before15 : i < 1318
  · exact checkSpan_sound span_checked_15 (by omega) (by omega)
  by_cases before16 : i < 1382
  · exact checkSpan_sound span_checked_16 (by omega) (by omega)
  exact checkSpan_sound span_checked_17 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 294 1425, anchorWord i = 38401407157 := by
  have joined_1 : ∑ i∈Ico 294 422, anchorWord i = 751558149 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 294 486, anchorWord i = 1157464242 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 294 550, anchorWord i = 1922627197 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 294 614, anchorWord i = 3019202336 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 294 678, anchorWord i = 4567987527 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 294 742, anchorWord i = 6825544443 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 294 806, anchorWord i = 9219593132 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 294 870, anchorWord i = 11166223267 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 294 934, anchorWord i = 13028988535 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 294 998, anchorWord i = 14826102585 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 294 1062, anchorWord i = 16206672364 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 294 1126, anchorWord i = 17601615001 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  have joined_13 : ∑ i∈Ico 294 1190, anchorWord i = 19178468987 :=
    combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)
  have joined_14 : ∑ i∈Ico 294 1254, anchorWord i = 21399716262 :=
    combine_cost anchorWord joined_13 span_cost_14 (by decide) (by decide)
  have joined_15 : ∑ i∈Ico 294 1318, anchorWord i = 24544488362 :=
    combine_cost anchorWord joined_14 span_cost_15 (by decide) (by decide)
  have joined_16 : ∑ i∈Ico 294 1382, anchorWord i = 29893663239 :=
    combine_cost anchorWord joined_15 span_cost_16 (by decide) (by decide)
  exact combine_cost anchorWord joined_16 span_cost_17 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 38401407157
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H2915
