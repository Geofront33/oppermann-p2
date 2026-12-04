import TerminalSpatialReplay.D9TerminalSpatialCheck1602A
import TerminalSpatialReplay.D9TerminalSpatialCheck1602B
import TerminalSpatialReplay.D9TerminalSpatialCheck1602C

/-! The complete spatial certificate for terminal height 1602. -/

namespace OppermannP2.D9Terminal.H1602

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 225
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 289
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 353
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 417
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 481
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 545
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 609
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 673
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 737
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  exact checkSpan_sound span_checked_9 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 161 772, anchorWord i = 108120580600 := by
  have joined_1 : ∑ i∈Ico 161 289, anchorWord i = 3685323602 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 161 353, anchorWord i = 8192963538 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 161 417, anchorWord i = 18029711081 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 161 481, anchorWord i = 26515406007 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 161 545, anchorWord i = 33172418989 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 161 609, anchorWord i = 39491581586 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 161 673, anchorWord i = 50437104266 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 161 737, anchorWord i = 69830412271 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  exact combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 108120580600
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1602
