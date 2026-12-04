import TerminalSpatialReplay.D9TerminalSpatialCheck3019A
import TerminalSpatialReplay.D9TerminalSpatialCheck3019B
import TerminalSpatialReplay.D9TerminalSpatialCheck3019C
import TerminalSpatialReplay.D9TerminalSpatialCheck3019D
import TerminalSpatialReplay.D9TerminalSpatialCheck3019E

/-! The complete spatial certificate for terminal height 3019. -/

namespace OppermannP2.D9Terminal.H3019

open Finset

set_option Elab.async false
set_option maxRecDepth 4000

attribute [local irreducible] level choice anchorWord

theorem choices_checked {i : ℕ} (hi : i∈anchor.bits) :
    valid anchor (choice i) i (level i) := by
  rw [bits_eq] at hi
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  by_cases before0 : i < 369
  · exact checkSpan_sound span_checked_0 (by omega) (by omega)
  by_cases before1 : i < 433
  · exact checkSpan_sound span_checked_1 (by omega) (by omega)
  by_cases before2 : i < 497
  · exact checkSpan_sound span_checked_2 (by omega) (by omega)
  by_cases before3 : i < 561
  · exact checkSpan_sound span_checked_3 (by omega) (by omega)
  by_cases before4 : i < 625
  · exact checkSpan_sound span_checked_4 (by omega) (by omega)
  by_cases before5 : i < 689
  · exact checkSpan_sound span_checked_5 (by omega) (by omega)
  by_cases before6 : i < 753
  · exact checkSpan_sound span_checked_6 (by omega) (by omega)
  by_cases before7 : i < 817
  · exact checkSpan_sound span_checked_7 (by omega) (by omega)
  by_cases before8 : i < 881
  · exact checkSpan_sound span_checked_8 (by omega) (by omega)
  by_cases before9 : i < 945
  · exact checkSpan_sound span_checked_9 (by omega) (by omega)
  by_cases before10 : i < 1009
  · exact checkSpan_sound span_checked_10 (by omega) (by omega)
  by_cases before11 : i < 1073
  · exact checkSpan_sound span_checked_11 (by omega) (by omega)
  by_cases before12 : i < 1137
  · exact checkSpan_sound span_checked_12 (by omega) (by omega)
  by_cases before13 : i < 1201
  · exact checkSpan_sound span_checked_13 (by omega) (by omega)
  by_cases before14 : i < 1265
  · exact checkSpan_sound span_checked_14 (by omega) (by omega)
  by_cases before15 : i < 1329
  · exact checkSpan_sound span_checked_15 (by omega) (by omega)
  by_cases before16 : i < 1393
  · exact checkSpan_sound span_checked_16 (by omega) (by omega)
  by_cases before17 : i < 1457
  · exact checkSpan_sound span_checked_17 (by omega) (by omega)
  exact checkSpan_sound span_checked_18 (by omega) (by omega)

theorem anchor_total : ∑ i∈Ico 305 1477, anchorWord i = 37371864046 := by
  have joined_1 : ∑ i∈Ico 305 433, anchorWord i = 700283671 :=
    combine_cost anchorWord span_cost_0 span_cost_1 (by decide) (by decide)
  have joined_2 : ∑ i∈Ico 305 497, anchorWord i = 1068730083 :=
    combine_cost anchorWord joined_1 span_cost_2 (by decide) (by decide)
  have joined_3 : ∑ i∈Ico 305 561, anchorWord i = 1753100314 :=
    combine_cost anchorWord joined_2 span_cost_3 (by decide) (by decide)
  have joined_4 : ∑ i∈Ico 305 625, anchorWord i = 2723344915 :=
    combine_cost anchorWord joined_3 span_cost_4 (by decide) (by decide)
  have joined_5 : ∑ i∈Ico 305 689, anchorWord i = 4055886517 :=
    combine_cost anchorWord joined_4 span_cost_5 (by decide) (by decide)
  have joined_6 : ∑ i∈Ico 305 753, anchorWord i = 6012149293 :=
    combine_cost anchorWord joined_5 span_cost_6 (by decide) (by decide)
  have joined_7 : ∑ i∈Ico 305 817, anchorWord i = 8316468098 :=
    combine_cost anchorWord joined_6 span_cost_7 (by decide) (by decide)
  have joined_8 : ∑ i∈Ico 305 881, anchorWord i = 10251736096 :=
    combine_cost anchorWord joined_7 span_cost_8 (by decide) (by decide)
  have joined_9 : ∑ i∈Ico 305 945, anchorWord i = 11981556112 :=
    combine_cost anchorWord joined_8 span_cost_9 (by decide) (by decide)
  have joined_10 : ∑ i∈Ico 305 1009, anchorWord i = 13680036697 :=
    combine_cost anchorWord joined_9 span_cost_10 (by decide) (by decide)
  have joined_11 : ∑ i∈Ico 305 1073, anchorWord i = 15263205213 :=
    combine_cost anchorWord joined_10 span_cost_11 (by decide) (by decide)
  have joined_12 : ∑ i∈Ico 305 1137, anchorWord i = 16336441945 :=
    combine_cost anchorWord joined_11 span_cost_12 (by decide) (by decide)
  have joined_13 : ∑ i∈Ico 305 1201, anchorWord i = 17604874165 :=
    combine_cost anchorWord joined_12 span_cost_13 (by decide) (by decide)
  have joined_14 : ∑ i∈Ico 305 1265, anchorWord i = 19266672091 :=
    combine_cost anchorWord joined_13 span_cost_14 (by decide) (by decide)
  have joined_15 : ∑ i∈Ico 305 1329, anchorWord i = 21755576588 :=
    combine_cost anchorWord joined_14 span_cost_15 (by decide) (by decide)
  have joined_16 : ∑ i∈Ico 305 1393, anchorWord i = 25321770092 :=
    combine_cost anchorWord joined_15 span_cost_16 (by decide) (by decide)
  have joined_17 : ∑ i∈Ico 305 1457, anchorWord i = 32457481739 :=
    combine_cost anchorWord joined_16 span_cost_17 (by decide) (by decide)
  exact combine_cost anchorWord joined_17 span_cost_18 (by decide) (by decide)

def certificate : SpatialCertificate anchor where
  wide := by decide +kernel
  levels := level
  rows := choice
  checked := fun _ hi => choices_checked hi
  total := 37371864046
  budget := by simpa only [bits_eq,anchorWord] using anchor_total.le

#print axioms certificate

end OppermannP2.D9Terminal.H3019
