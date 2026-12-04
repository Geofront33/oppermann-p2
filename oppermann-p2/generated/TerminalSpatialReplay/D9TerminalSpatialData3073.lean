import TerminalSpatialReplay.D9TerminalSpatialCheck3073A
import TerminalSpatialReplay.D9TerminalSpatialCheck3073B
import TerminalSpatialReplay.D9TerminalSpatialCheck3073C
import TerminalSpatialReplay.D9TerminalSpatialCheck3073D
import TerminalSpatialReplay.D9TerminalSpatialCheck3073E

/-! The complete spatial certificate for terminal height 3073. -/

namespace OppermannP2.D9Terminal.H3073

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 374
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 438
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 502
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 566
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 630
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 694
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 758
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 822
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 886
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 950
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 1014
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 1078
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1142
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  by_cases before13 : i < 1206
  · exact checkSpan_sound span_checked_13 (by omega) (by omega)
  by_cases before14 : i < 1270
  · exact checkSpan_sound span_checked_14 (by omega) (by omega)
  by_cases before15 : i < 1334
  · exact checkSpan_sound span_checked_15 (by omega) (by omega)
  by_cases before16 : i < 1398
  · exact checkSpan_sound span_checked_16 (by omega) (by omega)
  by_cases before17 : i < 1462
  · exact checkSpan_sound span_checked_17 (by omega) (by omega)
  exact checkSpan_sound span_checked_18 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 310 1504, anchorWord i = 37222698245 := by
  have joined_1 : ∑ i∈Ico 310 438, anchorWord i = 668073211 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 310 502, anchorWord i = 1031279210 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 310 566, anchorWord i = 1665132327 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 310 630, anchorWord i = 2573555111 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 310 694, anchorWord i = 3831774005 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 310 758, anchorWord i = 5616724290 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 310 822, anchorWord i = 7856042435 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 310 886, anchorWord i = 9771554792 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 310 950, anchorWord i = 11510617474 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 310 1014, anchorWord i = 13125140391 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 310 1078, anchorWord i = 14699510282 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 310 1142, anchorWord i = 15755444765 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  have joined_13 : ∑ i∈Ico 310 1206, anchorWord i = 17358462885 :=
    combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)
  have joined_14 : ∑ i∈Ico 310 1270, anchorWord i = 18692150666 :=
    combine_cost anchorWord joined_13 span_cost_14 (by decide) (by decide)
  have joined_15 : ∑ i∈Ico 310 1334, anchorWord i = 20928473985 :=
    combine_cost anchorWord joined_14 span_cost_15 (by decide) (by decide)
  have joined_16 : ∑ i∈Ico 310 1398, anchorWord i = 23925020457 :=
    combine_cost anchorWord joined_15 span_cost_16 (by decide) (by decide)
  have joined_17 : ∑ i∈Ico 310 1462, anchorWord i = 29145514053 :=
    combine_cost anchorWord joined_16 span_cost_17 (by decide) (by decide)
  exact combine_cost anchorWord joined_17 span_cost_18 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 37222698245
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H3073
