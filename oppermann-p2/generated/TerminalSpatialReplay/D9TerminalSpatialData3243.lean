import TerminalSpatialReplay.D9TerminalSpatialCheck3243A
import TerminalSpatialReplay.D9TerminalSpatialCheck3243B
import TerminalSpatialReplay.D9TerminalSpatialCheck3243C
import TerminalSpatialReplay.D9TerminalSpatialCheck3243D
import TerminalSpatialReplay.D9TerminalSpatialCheck3243E

/-! The complete spatial certificate for terminal height 3243. -/

namespace OppermannP2.D9Terminal.H3243

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 391
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 455
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 519
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 583
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 647
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 711
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 775
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 839
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 903
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 967
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 1031
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 1095
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1159
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  by_cases before13 : i < 1223
  · exact checkSpan_sound span_checked_13 (by omega) (by omega)
  by_cases before14 : i < 1287
  · exact checkSpan_sound span_checked_14 (by omega) (by omega)
  by_cases before15 : i < 1351
  · exact checkSpan_sound span_checked_15 (by omega) (by omega)
  by_cases before16 : i < 1415
  · exact checkSpan_sound span_checked_16 (by omega) (by omega)
  by_cases before17 : i < 1479
  · exact checkSpan_sound span_checked_17 (by omega) (by omega)
  by_cases before18 : i < 1543
  · exact checkSpan_sound span_checked_18 (by omega) (by omega)
  exact checkSpan_sound span_checked_19 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 327 1589, anchorWord i = 35473284496 := by
  have joined_1 : ∑ i∈Ico 327 455, anchorWord i = 635927187 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 327 519, anchorWord i = 947636179 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 327 583, anchorWord i = 1489963556 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 327 647, anchorWord i = 2239906497 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 327 711, anchorWord i = 3258599000 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 327 775, anchorWord i = 4683704382 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 327 839, anchorWord i = 6567553389 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 327 903, anchorWord i = 8561232572 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 327 967, anchorWord i = 10157033646 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 327 1031, anchorWord i = 11654917888 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 327 1095, anchorWord i = 13098547845 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 327 1159, anchorWord i = 14412419862 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  have joined_13 : ∑ i∈Ico 327 1223, anchorWord i = 15372881934 :=
    combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)
  have joined_14 : ∑ i∈Ico 327 1287, anchorWord i = 16692908570 :=
    combine_cost anchorWord joined_13 span_cost_14 (by decide) (by decide)
  have joined_15 : ∑ i∈Ico 327 1351, anchorWord i = 17922459467 :=
    combine_cost anchorWord joined_14 span_cost_15 (by decide) (by decide)
  have joined_16 : ∑ i∈Ico 327 1415, anchorWord i = 19974871810 :=
    combine_cost anchorWord joined_15 span_cost_16 (by decide) (by decide)
  have joined_17 : ∑ i∈Ico 327 1479, anchorWord i = 22758518639 :=
    combine_cost anchorWord joined_16 span_cost_17 (by decide) (by decide)
  have joined_18 : ∑ i∈Ico 327 1543, anchorWord i = 27405352139 :=
    combine_cost anchorWord joined_17 span_cost_18 (by decide) (by decide)
  exact combine_cost anchorWord joined_18 span_cost_19 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 35473284496
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H3243
