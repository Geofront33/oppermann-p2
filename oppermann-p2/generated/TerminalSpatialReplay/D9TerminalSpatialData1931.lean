import TerminalSpatialReplay.D9TerminalSpatialCheck1931A
import TerminalSpatialReplay.D9TerminalSpatialCheck1931B
import TerminalSpatialReplay.D9TerminalSpatialCheck1931C

/-! The complete spatial certificate for terminal height 1931. -/

namespace OppermannP2.D9Terminal.H1931

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 259
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 323
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 387
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 451
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 515
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 579
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 643
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 707
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 771
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 835
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 899
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  exact checkSpan_sound span_checked_11 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 195 933, anchorWord i = 54875403500 := by
  have joined_1 : ∑ i∈Ico 195 323, anchorWord i = 1868432588 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 195 387, anchorWord i = 3949188971 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 195 451, anchorWord i = 7503656675 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 195 515, anchorWord i = 13058121274 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 195 579, anchorWord i = 17974496482 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 195 643, anchorWord i = 22254929953 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 195 707, anchorWord i = 25611069048 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 195 771, anchorWord i = 29288248660 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 195 835, anchorWord i = 34163624307 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 195 899, anchorWord i = 43557685949 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  exact combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 54875403500
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1931
