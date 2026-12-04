import TerminalSpatialReplay.D9TerminalSpatialCheck1494A
import TerminalSpatialReplay.D9TerminalSpatialCheck1494B
import TerminalSpatialReplay.D9TerminalSpatialCheck1494C

/-! The complete spatial certificate for terminal height 1494. -/

namespace OppermannP2.D9Terminal.H1494

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 215
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 279
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 343
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 407
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 471
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 535
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 599
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 663
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  exact checkSpan_sound span_checked_8 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 151 718, anchorWord i = 146968447531 := by
  have joined_1 : ∑ i∈Ico 151 279, anchorWord i = 5251692264 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 151 343, anchorWord i = 12793433348 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 151 407, anchorWord i = 25590596486 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 151 471, anchorWord i = 36372502815 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 151 535, anchorWord i = 46097868760 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 151 599, anchorWord i = 62566851815 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 151 663, anchorWord i = 81513009114 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  exact combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 146968447531
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1494
