import TerminalSpatialReplay.D9TerminalSpatialCheck1447A
import TerminalSpatialReplay.D9TerminalSpatialCheck1447B
import TerminalSpatialReplay.D9TerminalSpatialCheck1447C

/-! The complete spatial certificate for terminal height 1447. -/

namespace OppermannP2.D9Terminal.H1447

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 209
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 273
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 337
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 401
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 465
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 529
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 593
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 657
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  exact checkSpan_sound span_checked_8 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 145 689, anchorWord i = 88097662810 := by
  have joined_1 : ∑ i∈Ico 145 273, anchorWord i = 5359805073 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 145 337, anchorWord i = 14142974828 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 145 401, anchorWord i = 28784353706 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 145 465, anchorWord i = 41044948473 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 145 529, anchorWord i = 50962276203 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 145 593, anchorWord i = 55238938229 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 145 657, anchorWord i = 71513071296 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  exact combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 88097662810
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1447
