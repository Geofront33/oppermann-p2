import TerminalSpatialReplay.D9TerminalSpatialCheck1550A
import TerminalSpatialReplay.D9TerminalSpatialCheck1550B
import TerminalSpatialReplay.D9TerminalSpatialCheck1550C

/-! The complete spatial certificate for terminal height 1550. -/

namespace OppermannP2.D9Terminal.H1550

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 219
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 283
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 347
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 411
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 475
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 539
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 603
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 667
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 731
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  exact checkSpan_sound span_checked_9 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 155 739, anchorWord i = 76153220382 := by
  have joined_1 : ∑ i∈Ico 155 283, anchorWord i = 2935605710 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 155 347, anchorWord i = 7662385462 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 155 411, anchorWord i = 15080077787 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 155 475, anchorWord i = 22122345481 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 155 539, anchorWord i = 28240758286 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 155 603, anchorWord i = 35841751929 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 155 667, anchorWord i = 48153260179 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 155 731, anchorWord i = 69153753342 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  exact combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 76153220382
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1550
