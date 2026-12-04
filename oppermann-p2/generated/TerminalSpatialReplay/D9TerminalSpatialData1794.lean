import TerminalSpatialReplay.D9TerminalSpatialCheck1794A
import TerminalSpatialReplay.D9TerminalSpatialCheck1794B
import TerminalSpatialReplay.D9TerminalSpatialCheck1794C

/-! The complete spatial certificate for terminal height 1794. -/

namespace OppermannP2.D9Terminal.H1794

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 243
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 307
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 371
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 435
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 499
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 563
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 627
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 691
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 755
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 819
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  exact checkSpan_sound span_checked_10 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 179 857, anchorWord i = 60222116565 := by
  have joined_1 : ∑ i∈Ico 179 307, anchorWord i = 3161223656 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 179 371, anchorWord i = 6149275591 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 179 435, anchorWord i = 12008231897 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 179 499, anchorWord i = 19431588983 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 179 563, anchorWord i = 26351179820 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 179 627, anchorWord i = 32459111686 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 179 691, anchorWord i = 37369866212 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 179 755, anchorWord i = 40988865316 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 179 819, anchorWord i = 50941186899 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  exact combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 60222116565
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1794
