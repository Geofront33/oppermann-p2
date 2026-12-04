import TerminalSpatialReplay.D9TerminalSpatialCheck2391A
import TerminalSpatialReplay.D9TerminalSpatialCheck2391B
import TerminalSpatialReplay.D9TerminalSpatialCheck2391C
import TerminalSpatialReplay.D9TerminalSpatialCheck2391D

/-! The complete spatial certificate for terminal height 2391. -/

namespace OppermannP2.D9Terminal.H2391

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 305
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 369
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 433
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 497
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 561
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 625
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 689
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 753
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 817
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 881
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 945
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 1009
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1073
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  by_cases before13 : i < 1137
  · exact checkSpan_sound span_checked_13 (by omega) (by omega)
  exact checkSpan_sound span_checked_14 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 241 1163, anchorWord i = 45214403748 := by
  have joined_1 : ∑ i∈Ico 241 369, anchorWord i = 1066217910 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 241 433, anchorWord i = 2018817047 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 241 497, anchorWord i = 3535945747 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 241 561, anchorWord i = 5877563619 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 241 625, anchorWord i = 9456613137 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 241 689, anchorWord i = 12807907806 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 241 753, anchorWord i = 15660654299 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 241 817, anchorWord i = 18305096521 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 241 881, anchorWord i = 20333203787 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 241 945, anchorWord i = 22611619652 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 241 1009, anchorWord i = 25175843669 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 241 1073, anchorWord i = 29580121500 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  have joined_13 : ∑ i∈Ico 241 1137, anchorWord i = 37819143921 :=
    combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)
  exact combine_cost anchorWord joined_13 span_cost_14 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 45214403748
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H2391
