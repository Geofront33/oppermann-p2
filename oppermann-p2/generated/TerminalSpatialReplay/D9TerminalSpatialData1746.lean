import TerminalSpatialReplay.D9TerminalSpatialCheck1746A
import TerminalSpatialReplay.D9TerminalSpatialCheck1746B
import TerminalSpatialReplay.D9TerminalSpatialCheck1746C

/-! The complete spatial certificate for terminal height 1746. -/

namespace OppermannP2.D9Terminal.H1746

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 240
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 304
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 368
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 432
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 496
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 560
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 624
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 688
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 752
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 816
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  exact checkSpan_sound span_checked_10 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 176 844, anchorWord i = 126442095206 := by
  have joined_1 : ∑ i∈Ico 176 304, anchorWord i = 5109512245 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 176 368, anchorWord i = 10057820321 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 176 432, anchorWord i = 19322724706 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 176 496, anchorWord i = 30514148402 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 176 560, anchorWord i = 41036204534 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 176 624, anchorWord i = 50674172999 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 176 688, anchorWord i = 57852246392 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 176 752, anchorWord i = 68940405476 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 176 816, anchorWord i = 95334042926 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  exact combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 126442095206
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1746
