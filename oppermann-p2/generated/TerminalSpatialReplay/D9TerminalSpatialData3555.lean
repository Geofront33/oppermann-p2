import TerminalSpatialReplay.D9TerminalSpatialCheck3555A
import TerminalSpatialReplay.D9TerminalSpatialCheck3555B
import TerminalSpatialReplay.D9TerminalSpatialCheck3555C
import TerminalSpatialReplay.D9TerminalSpatialCheck3555D
import TerminalSpatialReplay.D9TerminalSpatialCheck3555E
import TerminalSpatialReplay.D9TerminalSpatialCheck3555F

/-! The complete spatial certificate for terminal height 3555. -/

namespace OppermannP2.D9Terminal.H3555

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 423
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 487
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 551
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 615
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 679
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 743
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 807
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 871
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 935
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 999
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 1063
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 1127
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1191
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  by_cases before13 : i < 1255
  · exact checkSpan_sound span_checked_13 (by omega) (by omega)
  by_cases before14 : i < 1319
  · exact checkSpan_sound span_checked_14 (by omega) (by omega)
  by_cases before15 : i < 1383
  · exact checkSpan_sound span_checked_15 (by omega) (by omega)
  by_cases before16 : i < 1447
  · exact checkSpan_sound span_checked_16 (by omega) (by omega)
  by_cases before17 : i < 1511
  · exact checkSpan_sound span_checked_17 (by omega) (by omega)
  by_cases before18 : i < 1575
  · exact checkSpan_sound span_checked_18 (by omega) (by omega)
  by_cases before19 : i < 1639
  · exact checkSpan_sound span_checked_19 (by omega) (by omega)
  by_cases before20 : i < 1703
  · exact checkSpan_sound span_checked_20 (by omega) (by omega)
  exact checkSpan_sound span_checked_21 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 359 1745, anchorWord i = 32467633254 := by
  have joined_1 : ∑ i∈Ico 359 487, anchorWord i = 529114009 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 359 551, anchorWord i = 819013132 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 359 615, anchorWord i = 1188649021 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 359 679, anchorWord i = 1746532755 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 359 743, anchorWord i = 2477049538 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 359 807, anchorWord i = 3448736813 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 359 871, anchorWord i = 4754044752 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 359 935, anchorWord i = 6424096843 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 359 999, anchorWord i = 7987306688 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 359 1063, anchorWord i = 9279870793 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 359 1127, anchorWord i = 10549453837 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 359 1191, anchorWord i = 11737595746 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  have joined_13 : ∑ i∈Ico 359 1255, anchorWord i = 12915897041 :=
    combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)
  have joined_14 : ∑ i∈Ico 359 1319, anchorWord i = 13655792773 :=
    combine_cost anchorWord joined_13 span_cost_14 (by decide) (by decide)
  have joined_15 : ∑ i∈Ico 359 1383, anchorWord i = 14670811774 :=
    combine_cost anchorWord joined_14 span_cost_15 (by decide) (by decide)
  have joined_16 : ∑ i∈Ico 359 1447, anchorWord i = 15541061601 :=
    combine_cost anchorWord joined_15 span_cost_16 (by decide) (by decide)
  have joined_17 : ∑ i∈Ico 359 1511, anchorWord i = 16863021653 :=
    combine_cost anchorWord joined_16 span_cost_17 (by decide) (by decide)
  have joined_18 : ∑ i∈Ico 359 1575, anchorWord i = 18740495405 :=
    combine_cost anchorWord joined_17 span_cost_18 (by decide) (by decide)
  have joined_19 : ∑ i∈Ico 359 1639, anchorWord i = 21303190037 :=
    combine_cost anchorWord joined_18 span_cost_19 (by decide) (by decide)
  have joined_20 : ∑ i∈Ico 359 1703, anchorWord i = 25720841286 :=
    combine_cost anchorWord joined_19 span_cost_20 (by decide) (by decide)
  exact combine_cost anchorWord joined_20 span_cost_21 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 32467633254
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H3555
