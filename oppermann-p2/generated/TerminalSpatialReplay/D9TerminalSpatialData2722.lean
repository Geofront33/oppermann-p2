import TerminalSpatialReplay.D9TerminalSpatialCheck2722A
import TerminalSpatialReplay.D9TerminalSpatialCheck2722B
import TerminalSpatialReplay.D9TerminalSpatialCheck2722C
import TerminalSpatialReplay.D9TerminalSpatialCheck2722D
import TerminalSpatialReplay.D9TerminalSpatialCheck2722E

/-! The complete spatial certificate for terminal height 2722. -/

namespace OppermannP2.D9Terminal.H2722

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 339
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 403
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 467
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 531
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 595
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 659
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 723
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 787
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 851
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 915
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 979
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 1043
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1107
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  by_cases before13 : i < 1171
  · exact checkSpan_sound span_checked_13 (by omega) (by omega)
  by_cases before14 : i < 1235
  · exact checkSpan_sound span_checked_14 (by omega) (by omega)
  by_cases before15 : i < 1299
  · exact checkSpan_sound span_checked_15 (by omega) (by omega)
  exact checkSpan_sound span_checked_16 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 275 1328, anchorWord i = 40754302223 := by
  have joined_1 : ∑ i∈Ico 275 403, anchorWord i = 901157924 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 275 467, anchorWord i = 1503439079 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 275 531, anchorWord i = 2499892345 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 275 595, anchorWord i = 3948690136 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 275 659, anchorWord i = 6056310236 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 275 723, anchorWord i = 8935487931 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 275 787, anchorWord i = 11451366172 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 275 851, anchorWord i = 13611423785 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 275 915, anchorWord i = 15665120738 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 275 979, anchorWord i = 17475257205 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 275 1043, anchorWord i = 18959809113 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 275 1107, anchorWord i = 20597961496 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  have joined_13 : ∑ i∈Ico 275 1171, anchorWord i = 23138981860 :=
    combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)
  have joined_14 : ∑ i∈Ico 275 1235, anchorWord i = 26918053244 :=
    combine_cost anchorWord joined_13 span_cost_14 (by decide) (by decide)
  have joined_15 : ∑ i∈Ico 275 1299, anchorWord i = 33716150075 :=
    combine_cost anchorWord joined_14 span_cost_15 (by decide) (by decide)
  exact combine_cost anchorWord joined_15 span_cost_16 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 40754302223
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H2722
