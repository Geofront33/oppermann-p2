import TerminalSpatialReplay.D9TerminalSpatialCheck3427A
import TerminalSpatialReplay.D9TerminalSpatialCheck3427B
import TerminalSpatialReplay.D9TerminalSpatialCheck3427C
import TerminalSpatialReplay.D9TerminalSpatialCheck3427D
import TerminalSpatialReplay.D9TerminalSpatialCheck3427E
import TerminalSpatialReplay.D9TerminalSpatialCheck3427F

/-! The complete spatial certificate for terminal height 3427. -/

namespace OppermannP2.D9Terminal.H3427

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 410
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 474
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 538
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 602
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 666
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 730
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 794
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 858
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 922
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 986
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 1050
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 1114
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1178
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  by_cases before13 : i < 1242
  · exact checkSpan_sound span_checked_13 (by omega) (by omega)
  by_cases before14 : i < 1306
  · exact checkSpan_sound span_checked_14 (by omega) (by omega)
  by_cases before15 : i < 1370
  · exact checkSpan_sound span_checked_15 (by omega) (by omega)
  by_cases before16 : i < 1434
  · exact checkSpan_sound span_checked_16 (by omega) (by omega)
  by_cases before17 : i < 1498
  · exact checkSpan_sound span_checked_17 (by omega) (by omega)
  by_cases before18 : i < 1562
  · exact checkSpan_sound span_checked_18 (by omega) (by omega)
  by_cases before19 : i < 1626
  · exact checkSpan_sound span_checked_19 (by omega) (by omega)
  exact checkSpan_sound span_checked_20 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 346 1681, anchorWord i = 33463209566 := by
  have joined_1 : ∑ i∈Ico 346 474, anchorWord i = 574539581 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 346 538, anchorWord i = 853683588 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 346 602, anchorWord i = 1284656827 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 346 666, anchorWord i = 1905264019 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 346 730, anchorWord i = 2742731004 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 346 794, anchorWord i = 3860150829 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 346 858, anchorWord i = 5403431632 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 346 922, anchorWord i = 7225747015 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 346 986, anchorWord i = 8818823224 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 346 1050, anchorWord i = 10195351814 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 346 1114, anchorWord i = 11515141722 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 346 1178, anchorWord i = 12792513099 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  have joined_13 : ∑ i∈Ico 346 1242, anchorWord i = 13856207527 :=
    combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)
  have joined_14 : ∑ i∈Ico 346 1306, anchorWord i = 14738043392 :=
    combine_cost anchorWord joined_13 span_cost_14 (by decide) (by decide)
  have joined_15 : ∑ i∈Ico 346 1370, anchorWord i = 15766691093 :=
    combine_cost anchorWord joined_14 span_cost_15 (by decide) (by decide)
  have joined_16 : ∑ i∈Ico 346 1434, anchorWord i = 17053783782 :=
    combine_cost anchorWord joined_15 span_cost_16 (by decide) (by decide)
  have joined_17 : ∑ i∈Ico 346 1498, anchorWord i = 18859310707 :=
    combine_cost anchorWord joined_16 span_cost_17 (by decide) (by decide)
  have joined_18 : ∑ i∈Ico 346 1562, anchorWord i = 21376092266 :=
    combine_cost anchorWord joined_17 span_cost_18 (by decide) (by decide)
  have joined_19 : ∑ i∈Ico 346 1626, anchorWord i = 25378235469 :=
    combine_cost anchorWord joined_18 span_cost_19 (by decide) (by decide)
  exact combine_cost anchorWord joined_19 span_cost_20 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 33463209566
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H3427
