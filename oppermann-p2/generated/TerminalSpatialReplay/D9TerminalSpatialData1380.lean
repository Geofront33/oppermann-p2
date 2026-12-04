import TerminalSpatialReplay.D9TerminalSpatialCheck1380A
import TerminalSpatialReplay.D9TerminalSpatialCheck1380B
import TerminalSpatialReplay.D9TerminalSpatialCheck1380C

/-! The complete spatial certificate for terminal height 1380. -/

namespace OppermannP2.D9Terminal.H1380

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 203
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 267
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 331
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 395
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 459
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 523
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 587
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 651
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  exact checkSpan_sound span_checked_8 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 139 661, anchorWord i = 88632944696 := by
  have joined_1 : ∑ i∈Ico 139 267, anchorWord i = 6365777552 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 139 331, anchorWord i = 12501401887 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 139 395, anchorWord i = 23906323015 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 139 459, anchorWord i = 36659530168 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 139 523, anchorWord i = 44747008093 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 139 587, anchorWord i = 51484023540 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 139 651, anchorWord i = 77595275770 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  exact combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 88632944696
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1380
