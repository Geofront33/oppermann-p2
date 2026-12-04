import TerminalSpatialReplay.D9TerminalSpatialCheck1642A
import TerminalSpatialReplay.D9TerminalSpatialCheck1642B
import TerminalSpatialReplay.D9TerminalSpatialCheck1642C

/-! The complete spatial certificate for terminal height 1642. -/

namespace OppermannP2.D9Terminal.H1642

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 228
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 292
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 356
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 420
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 484
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 548
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 612
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 676
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 740
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  exact checkSpan_sound span_checked_9 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 164 784, anchorWord i = 46822937561 := by
  have joined_1 : ∑ i∈Ico 164 292, anchorWord i = 1543734376 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 164 356, anchorWord i = 3637161805 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 164 420, anchorWord i = 8160049547 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 164 484, anchorWord i = 12465431879 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 164 548, anchorWord i = 15738998658 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 164 612, anchorWord i = 19474271310 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 164 676, anchorWord i = 25376079782 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 164 740, anchorWord i = 32777269779 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  exact combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 46822937561
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1642
