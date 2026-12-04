import TerminalSpatialReplay.D9TerminalSpatialCheck2318A
import TerminalSpatialReplay.D9TerminalSpatialCheck2318B
import TerminalSpatialReplay.D9TerminalSpatialCheck2318C
import TerminalSpatialReplay.D9TerminalSpatialCheck2318D

/-! The complete spatial certificate for terminal height 2318. -/

namespace OppermannP2.D9Terminal.H2318

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 298
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 362
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 426
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 490
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 554
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 618
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 682
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 746
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 810
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 874
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 938
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 1002
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1066
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  exact checkSpan_sound span_checked_13 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 234 1126, anchorWord i = 46648276987 := by
  have joined_1 : ∑ i∈Ico 234 362, anchorWord i = 1175466656 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 234 426, anchorWord i = 2235347716 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 234 490, anchorWord i = 4022716336 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 234 554, anchorWord i = 6731122216 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 234 618, anchorWord i = 10753767985 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 234 682, anchorWord i = 14116075036 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 234 746, anchorWord i = 17053726640 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 234 810, anchorWord i = 19934956232 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 234 874, anchorWord i = 21885670377 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 234 938, anchorWord i = 24435037535 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 234 1002, anchorWord i = 28015058790 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 234 1066, anchorWord i = 33752605027 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  exact combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 46648276987
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H2318
