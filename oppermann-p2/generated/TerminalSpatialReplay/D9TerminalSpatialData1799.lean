import TerminalSpatialReplay.D9TerminalSpatialCheck1799A
import TerminalSpatialReplay.D9TerminalSpatialCheck1799B
import TerminalSpatialReplay.D9TerminalSpatialCheck1799C

/-! The complete spatial certificate for terminal height 1799. -/

namespace OppermannP2.D9Terminal.H1799

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 245
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 309
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 373
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 437
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 501
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 565
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 629
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 693
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 757
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 821
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  exact checkSpan_sound span_checked_10 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 181 871, anchorWord i = 125601548089 := by
  have joined_1 : ∑ i∈Ico 181 309, anchorWord i = 3211637890 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 181 373, anchorWord i = 7244882405 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 181 437, anchorWord i = 13892290026 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 181 501, anchorWord i = 23762339291 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 181 565, anchorWord i = 32834540515 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 181 629, anchorWord i = 40871528626 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 181 693, anchorWord i = 46754032740 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 181 757, anchorWord i = 55141521433 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 181 821, anchorWord i = 79459638264 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  exact combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 125601548089
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H1799
