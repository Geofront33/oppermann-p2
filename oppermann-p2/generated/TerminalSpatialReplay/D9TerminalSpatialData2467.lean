import TerminalSpatialReplay.D9TerminalSpatialCheck2467A
import TerminalSpatialReplay.D9TerminalSpatialCheck2467B
import TerminalSpatialReplay.D9TerminalSpatialCheck2467C
import TerminalSpatialReplay.D9TerminalSpatialCheck2467D

/-! The complete spatial certificate for terminal height 2467. -/

namespace OppermannP2.D9Terminal.H2467

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 313
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 377
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 441
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 505
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 569
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 633
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 697
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 761
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 825
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 889
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 953
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 1017
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1081
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  by_cases before13 : i < 1145
  · exact checkSpan_sound span_checked_13 (by omega) (by omega)
  exact checkSpan_sound span_checked_14 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 249 1201, anchorWord i = 44370690264 := by
  have joined_1 : ∑ i∈Ico 249 377, anchorWord i = 1009743260 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 249 441, anchorWord i = 1833441822 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 249 505, anchorWord i = 3213221573 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 249 569, anchorWord i = 5292816929 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 249 633, anchorWord i = 8461965244 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 249 697, anchorWord i = 11777893744 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 249 761, anchorWord i = 14481232947 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 249 825, anchorWord i = 17055526523 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 249 889, anchorWord i = 19197954377 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 249 953, anchorWord i = 21251007673 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 249 1017, anchorWord i = 23339375408 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 249 1081, anchorWord i = 26937697919 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  have joined_13 : ∑ i∈Ico 249 1145, anchorWord i = 32550844898 :=
    combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)
  exact combine_cost anchorWord joined_13 span_cost_14 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 44370690264
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H2467
