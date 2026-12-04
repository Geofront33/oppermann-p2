import TerminalSpatialReplay.D9TerminalSpatialCheck2184A
import TerminalSpatialReplay.D9TerminalSpatialCheck2184B
import TerminalSpatialReplay.D9TerminalSpatialCheck2184C
import TerminalSpatialReplay.D9TerminalSpatialCheck2184D

/-! The complete spatial certificate for terminal height 2184. -/

namespace OppermannP2.D9Terminal.H2184

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 284
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 348
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 412
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 476
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 540
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 604
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 668
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 732
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 796
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 860
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 924
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 988
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1052
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  exact checkSpan_sound span_checked_13 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 220 1059, anchorWord i = 48788346959 := by
  have joined_1 : ∑ i∈Ico 220 348, anchorWord i = 1343573014 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 220 412, anchorWord i = 2710980354 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 220 476, anchorWord i = 4889825964 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 220 540, anchorWord i = 8422290197 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 220 604, anchorWord i = 12765183172 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 220 668, anchorWord i = 16229962699 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 220 732, anchorWord i = 19487686232 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 220 796, anchorWord i = 22065876360 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 220 860, anchorWord i = 24588275089 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 220 924, anchorWord i = 27946569880 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 220 988, anchorWord i = 33580764985 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 220 1052, anchorWord i = 45962854692 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  exact combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 48788346959
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H2184
