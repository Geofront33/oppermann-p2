import TerminalSpatialReplay.D9TerminalSpatialCheck1454A
import TerminalSpatialReplay.D9TerminalSpatialCheck1454B
import TerminalSpatialReplay.D9TerminalSpatialCheck1454C

/-! The complete spatial certificate for terminal height 1454. -/

namespace OppermannP2.D9Terminal.H1454

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 210
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 274
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 338
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 402
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 466
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 530
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 594
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 658
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  exact checkSpan_sound span_checked_8 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 146 698, anchorWord i = 112729661382 := by
  have joined_1 : ∑ i∈Ico 146 274, anchorWord i = 7281747777 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 146 338, anchorWord i = 18091738244 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 146 402, anchorWord i = 34606014819 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 146 466, anchorWord i = 46636559923 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 146 530, anchorWord i = 57921989692 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 146 594, anchorWord i = 61952577666 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 146 658, anchorWord i = 86516821356 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  exact combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 112729661382
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1454
