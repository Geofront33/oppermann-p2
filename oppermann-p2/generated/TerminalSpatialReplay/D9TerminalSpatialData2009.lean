import TerminalSpatialReplay.D9TerminalSpatialCheck2009A
import TerminalSpatialReplay.D9TerminalSpatialCheck2009B
import TerminalSpatialReplay.D9TerminalSpatialCheck2009C
import TerminalSpatialReplay.D9TerminalSpatialCheck2009D

/-! The complete spatial certificate for terminal height 2009. -/

namespace OppermannP2.D9Terminal.H2009

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 267
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 331
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 395
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 459
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 523
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 587
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 651
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 715
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 779
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 843
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 907
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 971
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  exact checkSpan_sound span_checked_12 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 203 972, anchorWord i = 52847092184 := by
  have joined_1 : ∑ i∈Ico 203 331, anchorWord i = 1626861464 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 203 395, anchorWord i = 3439811185 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 203 459, anchorWord i = 6418022370 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 203 523, anchorWord i = 11436076941 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 203 587, anchorWord i = 16098251845 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 203 651, anchorWord i = 20064928679 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 203 715, anchorWord i = 23783836398 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 203 779, anchorWord i = 26827551208 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 203 843, anchorWord i = 30451605195 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 203 907, anchorWord i = 36941563574 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 203 971, anchorWord i = 52439022980 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  exact combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 52847092184
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H2009
