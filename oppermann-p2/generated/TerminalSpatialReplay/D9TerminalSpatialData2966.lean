import TerminalSpatialReplay.D9TerminalSpatialCheck2966A
import TerminalSpatialReplay.D9TerminalSpatialCheck2966B
import TerminalSpatialReplay.D9TerminalSpatialCheck2966C
import TerminalSpatialReplay.D9TerminalSpatialCheck2966D
import TerminalSpatialReplay.D9TerminalSpatialCheck2966E

/-! The complete spatial certificate for terminal height 2966. -/

namespace OppermannP2.D9Terminal.H2966

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 363
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 427
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 491
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 555
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 619
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 683
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 747
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 811
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 875
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 939
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 1003
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 1067
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1131
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  by_cases before13 : i < 1195
  · exact checkSpan_sound span_checked_13 (by omega) (by omega)
  by_cases before14 : i < 1259
  · exact checkSpan_sound span_checked_14 (by omega) (by omega)
  by_cases before15 : i < 1323
  · exact checkSpan_sound span_checked_15 (by omega) (by omega)
  by_cases before16 : i < 1387
  · exact checkSpan_sound span_checked_16 (by omega) (by omega)
  exact checkSpan_sound span_checked_17 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 299 1450, anchorWord i = 38166936197 := by
  have joined_1 : ∑ i∈Ico 299 427, anchorWord i = 798203646 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 299 491, anchorWord i = 1212183459 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 299 555, anchorWord i = 1962050695 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 299 619, anchorWord i = 3010504821 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 299 683, anchorWord i = 4456339356 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 299 747, anchorWord i = 6591457074 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 299 811, anchorWord i = 8989761147 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 299 875, anchorWord i = 10917215265 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 299 939, anchorWord i = 12737569514 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 299 1003, anchorWord i = 14498401305 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 299 1067, anchorWord i = 16007598194 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 299 1131, anchorWord i = 17329367632 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  have joined_13 : ∑ i∈Ico 299 1195, anchorWord i = 18878080399 :=
    combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)
  have joined_14 : ∑ i∈Ico 299 1259, anchorWord i = 20708558739 :=
    combine_cost anchorWord joined_13 span_cost_14 (by decide) (by decide)
  have joined_15 : ∑ i∈Ico 299 1323, anchorWord i = 23538142987 :=
    combine_cost anchorWord joined_14 span_cost_15 (by decide) (by decide)
  have joined_16 : ∑ i∈Ico 299 1387, anchorWord i = 27903985570 :=
    combine_cost anchorWord joined_15 span_cost_16 (by decide) (by decide)
  exact combine_cost anchorWord joined_16 span_cost_17 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 38166936197
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H2966
