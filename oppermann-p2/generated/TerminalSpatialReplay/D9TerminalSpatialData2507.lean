import TerminalSpatialReplay.D9TerminalSpatialCheck2507A
import TerminalSpatialReplay.D9TerminalSpatialCheck2507B
import TerminalSpatialReplay.D9TerminalSpatialCheck2507C
import TerminalSpatialReplay.D9TerminalSpatialCheck2507D

/-! The complete spatial certificate for terminal height 2507. -/

namespace OppermannP2.D9Terminal.H2507

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 317
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 381
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 445
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 509
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 573
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 637
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 701
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 765
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 829
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 893
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 957
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 1021
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1085
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  by_cases before13 : i < 1149
  · exact checkSpan_sound span_checked_13 (by omega) (by omega)
  by_cases before14 : i < 1213
  · exact checkSpan_sound span_checked_14 (by omega) (by omega)
  exact checkSpan_sound span_checked_15 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 253 1221, anchorWord i = 43855488272 := by
  have joined_1 : ∑ i∈Ico 253 381, anchorWord i = 975552100 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 253 445, anchorWord i = 1762963936 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 253 509, anchorWord i = 3052847370 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 253 573, anchorWord i = 5027325305 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 253 637, anchorWord i = 8000824383 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 253 701, anchorWord i = 11227884667 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 253 765, anchorWord i = 13860701731 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 253 829, anchorWord i = 16335255159 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 253 893, anchorWord i = 18624067466 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 253 957, anchorWord i = 20453367626 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 253 1021, anchorWord i = 22574780446 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 253 1085, anchorWord i = 25636192524 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  have joined_13 : ∑ i∈Ico 253 1149, anchorWord i = 30461374757 :=
    combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)
  have joined_14 : ∑ i∈Ico 253 1213, anchorWord i = 41056879813 :=
    combine_cost anchorWord joined_13 span_cost_14 (by decide) (by decide)
  exact combine_cost anchorWord joined_14 span_cost_15 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 43855488272
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H2507
