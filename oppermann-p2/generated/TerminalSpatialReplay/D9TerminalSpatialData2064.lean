import TerminalSpatialReplay.D9TerminalSpatialCheck2064A
import TerminalSpatialReplay.D9TerminalSpatialCheck2064B
import TerminalSpatialReplay.D9TerminalSpatialCheck2064C
import TerminalSpatialReplay.D9TerminalSpatialCheck2064D

/-! The complete spatial certificate for terminal height 2064. -/

namespace OppermannP2.D9Terminal.H2064

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 272
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 336
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 400
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 464
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 528
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 592
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 656
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 720
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 784
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 848
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 912
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 976
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  exact checkSpan_sound span_checked_12 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 208 999, anchorWord i = 51375767159 := by
  have joined_1 : ∑ i∈Ico 208 336, anchorWord i = 1549223619 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 208 400, anchorWord i = 3213623329 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 208 464, anchorWord i = 5930805110 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 208 528, anchorWord i = 10450594662 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 208 592, anchorWord i = 15067198512 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 208 656, anchorWord i = 18867498073 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 208 720, anchorWord i = 22513944437 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 208 784, anchorWord i = 25292597602 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 208 848, anchorWord i = 28276652830 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 208 912, anchorWord i = 33661135212 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 208 976, anchorWord i = 43601022525 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  exact combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 51375767159
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H2064
