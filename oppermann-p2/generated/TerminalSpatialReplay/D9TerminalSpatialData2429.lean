import TerminalSpatialReplay.D9TerminalSpatialCheck2429A
import TerminalSpatialReplay.D9TerminalSpatialCheck2429B
import TerminalSpatialReplay.D9TerminalSpatialCheck2429C
import TerminalSpatialReplay.D9TerminalSpatialCheck2429D

/-! The complete spatial certificate for terminal height 2429. -/

namespace OppermannP2.D9Terminal.H2429

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 309
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 373
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 437
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 501
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 565
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 629
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 693
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 757
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 821
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 885
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 949
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 1013
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1077
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  by_cases before13 : i < 1141
  · exact checkSpan_sound span_checked_13 (by omega) (by omega)
  exact checkSpan_sound span_checked_14 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 245 1182, anchorWord i = 44703787829 := by
  have joined_1 : ∑ i∈Ico 245 373, anchorWord i = 1034501780 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 245 437, anchorWord i = 1921203772 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 245 501, anchorWord i = 3381545693 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 245 565, anchorWord i = 5607230545 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 245 629, anchorWord i = 9003000337 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 245 693, anchorWord i = 12321024945 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 245 757, anchorWord i = 15099998521 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 245 821, anchorWord i = 17687389181 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 245 885, anchorWord i = 19771935131 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 245 949, anchorWord i = 21721757882 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 245 1013, anchorWord i = 24162804344 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 245 1077, anchorWord i = 28192531038 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  have joined_13 : ∑ i∈Ico 245 1141, anchorWord i = 34874458379 :=
    combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)
  exact combine_cost anchorWord joined_13 span_cost_14 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 44703787829
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H2429
