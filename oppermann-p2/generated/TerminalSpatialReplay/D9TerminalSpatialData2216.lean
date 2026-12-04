import TerminalSpatialReplay.D9TerminalSpatialCheck2216A
import TerminalSpatialReplay.D9TerminalSpatialCheck2216B
import TerminalSpatialReplay.D9TerminalSpatialCheck2216C
import TerminalSpatialReplay.D9TerminalSpatialCheck2216D

/-! The complete spatial certificate for terminal height 2216. -/

namespace OppermannP2.D9Terminal.H2216

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 287
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 351
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 415
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 479
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 543
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 607
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 671
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 735
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 799
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 863
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 927
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 991
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1055
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  exact checkSpan_sound span_checked_13 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 223 1075, anchorWord i = 48170590038 := by
  have joined_1 : ∑ i∈Ico 223 351, anchorWord i = 1289692546 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 223 415, anchorWord i = 2544005001 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 223 479, anchorWord i = 4610570608 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 223 543, anchorWord i = 7988658596 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 223 607, anchorWord i = 12312807804 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 223 671, anchorWord i = 15649652713 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 223 735, anchorWord i = 18909293436 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 223 799, anchorWord i = 21609412720 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 223 863, anchorWord i = 23820042538 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 223 927, anchorWord i = 26771552485 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 223 991, anchorWord i = 31829440985 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 223 1055, anchorWord i = 41634401160 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  exact combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 48170590038
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H2216
