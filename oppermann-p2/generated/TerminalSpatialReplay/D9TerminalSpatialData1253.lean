import TerminalSpatialReplay.D9TerminalSpatialCheck1253A
import TerminalSpatialReplay.D9TerminalSpatialCheck1253B

/-! The complete spatial certificate for terminal height 1253. -/

namespace OppermannP2.D9Terminal.H1253

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 201
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 265
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 329
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 393
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 457
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 521
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 585
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  exact checkSpan_sound span_checked_7 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 137 589, anchorWord i = 39311294455 := by
  have joined_1 : ∑ i∈Ico 137 265, anchorWord i = 6259384972 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 137 329, anchorWord i = 12020779824 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 137 393, anchorWord i = 17377365599 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 137 457, anchorWord i = 22463249456 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 137 521, anchorWord i = 26876485015 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 137 585, anchorWord i = 37910917042 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  exact combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 39311294455
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1253
