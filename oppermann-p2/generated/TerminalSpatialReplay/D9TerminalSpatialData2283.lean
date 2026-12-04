import TerminalSpatialReplay.D9TerminalSpatialCheck2283A
import TerminalSpatialReplay.D9TerminalSpatialCheck2283B
import TerminalSpatialReplay.D9TerminalSpatialCheck2283C
import TerminalSpatialReplay.D9TerminalSpatialCheck2283D

/-! The complete spatial certificate for terminal height 2283. -/

namespace OppermannP2.D9Terminal.H2283

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 294
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 358
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 422
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 486
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 550
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 614
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 678
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 742
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 806
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 870
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 934
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 998
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1062
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  exact checkSpan_sound span_checked_13 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 230 1109, anchorWord i = 47011323352 := by
  have joined_1 : ∑ i∈Ico 230 358, anchorWord i = 1156592460 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 230 422, anchorWord i = 2280917307 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 230 486, anchorWord i = 4074133152 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 230 550, anchorWord i = 6988139994 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 230 614, anchorWord i = 11006193086 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 230 678, anchorWord i = 14409440325 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 230 742, anchorWord i = 17473426435 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 230 806, anchorWord i = 20337381578 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 230 870, anchorWord i = 22310743456 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 230 934, anchorWord i = 24738236515 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 230 998, anchorWord i = 28787931964 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 230 1062, anchorWord i = 35448111143 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  exact combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 47011323352
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H2283
