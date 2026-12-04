import TerminalSpatialReplay.D9TerminalSpatialCheck1407A
import TerminalSpatialReplay.D9TerminalSpatialCheck1407B
import TerminalSpatialReplay.D9TerminalSpatialCheck1407C

/-! The complete spatial certificate for terminal height 1407. -/

namespace OppermannP2.D9Terminal.H1407

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 205
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 269
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 333
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 397
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 461
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 525
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 589
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 653
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  exact checkSpan_sound span_checked_8 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 141 670, anchorWord i = 81859588856 := by
  have joined_1 : ∑ i∈Ico 141 269, anchorWord i = 5431233919 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 141 333, anchorWord i = 12208525952 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 141 397, anchorWord i = 25442698501 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 141 461, anchorWord i = 38625208556 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 141 525, anchorWord i = 47642009460 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 141 589, anchorWord i = 52628959167 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 141 653, anchorWord i = 70405689943 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  exact combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 81859588856
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1407
