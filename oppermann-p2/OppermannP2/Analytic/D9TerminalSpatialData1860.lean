import OppermannP2.Analytic.D9TerminalSpatialCheck1860A
import OppermannP2.Analytic.D9TerminalSpatialCheck1860B
import OppermannP2.Analytic.D9TerminalSpatialCheck1860C

/-! The complete spatial certificate for terminal height 1860. -/

namespace OppermannP2.D9Terminal.H1860

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 251
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 315
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 379
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 443
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 507
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 571
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 635
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 699
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 763
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 827
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 891
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  exact checkSpan_sound span_checked_11 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 187 897, anchorWord i = 56291813854 := by
  have joined_1 : ∑ i∈Ico 187 315, anchorWord i = 2035154739 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 187 379, anchorWord i = 4429707207 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 187 443, anchorWord i = 8662219077 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 187 507, anchorWord i = 14934142523 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 187 571, anchorWord i = 19931125269 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 187 635, anchorWord i = 24412238790 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 187 699, anchorWord i = 27938881170 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 187 763, anchorWord i = 32032972701 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 187 827, anchorWord i = 38834280384 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 187 891, anchorWord i = 53653509317 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  exact combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 56291813854
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1860
