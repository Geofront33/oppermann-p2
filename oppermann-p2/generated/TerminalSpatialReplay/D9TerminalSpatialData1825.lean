import TerminalSpatialReplay.D9TerminalSpatialCheck1825A
import TerminalSpatialReplay.D9TerminalSpatialCheck1825B
import TerminalSpatialReplay.D9TerminalSpatialCheck1825C

/-! The complete spatial certificate for terminal height 1825. -/

namespace OppermannP2.D9Terminal.H1825

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 248
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 312
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 376
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 440
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 504
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 568
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 632
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 696
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 760
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 824
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  exact checkSpan_sound span_checked_10 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 184 882, anchorWord i = 47568322940 := by
  have joined_1 : ∑ i∈Ico 184 312, anchorWord i = 1944649184 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 184 376, anchorWord i = 3896030139 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 184 440, anchorWord i = 7353075470 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 184 504, anchorWord i = 12373132518 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 184 568, anchorWord i = 16718399845 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 184 632, anchorWord i = 20761584719 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 184 696, anchorWord i = 24000868642 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 184 760, anchorWord i = 26338492300 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 184 824, anchorWord i = 33499131760 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  exact combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 47568322940
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1825
