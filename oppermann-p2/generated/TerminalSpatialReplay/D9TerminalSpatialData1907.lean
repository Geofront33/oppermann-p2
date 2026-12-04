import TerminalSpatialReplay.D9TerminalSpatialCheck1907A
import TerminalSpatialReplay.D9TerminalSpatialCheck1907B
import TerminalSpatialReplay.D9TerminalSpatialCheck1907C

/-! The complete spatial certificate for terminal height 1907. -/

namespace OppermannP2.D9Terminal.H1907

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 256
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 320
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 384
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 448
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 512
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 576
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 640
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 704
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 768
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 832
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 896
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  exact checkSpan_sound span_checked_11 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 192 921, anchorWord i = 55435842006 := by
  have joined_1 : ∑ i∈Ico 192 320, anchorWord i = 1914579166 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 192 384, anchorWord i = 4073821589 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 192 448, anchorWord i = 7849137693 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 192 512, anchorWord i = 13632282205 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 192 576, anchorWord i = 18461347252 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 192 640, anchorWord i = 22806511054 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 192 704, anchorWord i = 26138268585 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 192 768, anchorWord i = 30092930334 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 192 832, anchorWord i = 35634060725 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 192 896, anchorWord i = 46216438494 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  exact combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 55435842006
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1907
