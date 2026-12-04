import OppermannP2.HalfTerminalQuadraticRebate800WideStages
import OppermannP2.FiniteTerminalHead.FirstNineActualTail
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanReads2To6
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryScanReads6To10

/-! The initial state and the first six exact stages of the wide replay. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800WideRows

open Rebate800Initial (ordinaryReplay HardAgrees ordinaryHard_step ordinary_active)
open OrdinaryPackedRuns (PackedState scanReads_hard)
open Rebate800Schedule (headSlot)
open Rebate800StageReads (headAt)
open Rebate800RightEndpoints.FirstNineActualBands (stageWords)
open private columns column column_lookup words_valid points from
  OppermannP2.FiniteTerminalHead.FirstNineActualBands
open private Rebate800OrdinaryStage1.firstHard from
  OppermannP2.HalfTerminalQuadraticRebate800OrdinaryStage1
open private Rebate800OrdinaryStage2.hardCheck from
  OppermannP2.HalfTerminalQuadraticRebate800OrdinaryStage2
open private Rebate800OrdinaryStage3.hardCheck from
  OppermannP2.HalfTerminalQuadraticRebate800OrdinaryStages3To8
open private Rebate800OrdinaryStage4.hardCheck from
  OppermannP2.HalfTerminalQuadraticRebate800OrdinaryStages3To8
open private Rebate800OrdinaryStage5.hardCheck from
  OppermannP2.HalfTerminalQuadraticRebate800OrdinaryStages3To8
open private Rebate800OrdinaryStage6.hardCheck from
  OppermannP2.HalfTerminalQuadraticRebate800OrdinaryStages3To8

set_option Elab.async false
set_option maxRecDepth 55000
set_option maxHeartbeats 3000000

private theorem packed_hard {slot : ℕ} {p : PackedState}
    (hard : HardAgrees slot p.hardWords) : HardPos slot p.read :=
  fun s live => (hard s live).1.symm

private theorem hard2 : HardAgrees 2 Rebate800OrdinaryStage2.packed.hardWords :=
  ordinaryHard_step (ordinary_active 1) Rebate800OrdinaryStage1.firstHard Rebate800OrdinaryStage2.hardCheck

private theorem hard3 : HardAgrees 3 Rebate800OrdinaryStage3.packed.hardWords :=
  ordinaryHard_step (ordinary_active 2) hard2 Rebate800OrdinaryStage3.hardCheck

private theorem hard4 : HardAgrees 4 Rebate800OrdinaryStage4.packed.hardWords :=
  ordinaryHard_step (ordinary_active 3) hard3 Rebate800OrdinaryStage4.hardCheck

private theorem hard5 : HardAgrees 5 Rebate800OrdinaryStage5.packed.hardWords :=
  ordinaryHard_step (ordinary_active 4) hard4 Rebate800OrdinaryStage5.hardCheck

private theorem hard6 : HardAgrees 6 Rebate800OrdinaryStage6.packed.hardWords :=
  ordinaryHard_step (ordinary_active 5) hard5 Rebate800OrdinaryStage6.hardCheck

private theorem seedHard (j : Fin 9) (small : j.val < 7) : HardPos j.val (stageWords j) := by
  fin_cases j
  · intro address _
    change Rebate800Initial.initial.hard.pos address = (ordinaryReplay 0).hard.pos address
    rw [ordinaryReplay.eq_1]
  · exact fun s live => (Rebate800OrdinaryStage1.firstHard s live).1.symm
  · exact packed_hard hard2
  · exact packed_hard hard3
  · exact packed_hard hard4
  · exact packed_hard hard5
  · exact packed_hard hard6
  · exact (by decide : ¬ (7:ℕ) < 7).elim small
  · exact (by decide : ¬ (8:ℕ) < 7).elim small

private theorem start_head_slice : checkHeadSlice 1600 columns = true := by decide +kernel

private theorem seed_head (j : Fin 9) : HeadPoints j.val (stageWords j) := by
  intro k lower upper used
  have atScore : 1600+j.val = k := by
    have jlt := j.isLt
    unfold headSlot Rebate800Schedule.count at used
    split_ifs at used <;> omega
  have eqCol : headAt 1600 columns k = column j := by
    unfold headAt
    rw [ite_eq_left lower, ←atScore, Nat.add_sub_cancel_left, column_lookup]
    rfl
  have tapeEnd : 1600 + columns.length = 1609 := by decide +kernel
  rw [←headAt_eq_headColumn_of_slice start_head_slice lower (by omega), eqCol]
  exact points j

theorem first_seven_wide : WideCoveredStages 25000 0 7 := by
  intro n A lo hi large fits band scope side slot _ small
  let j : Fin 9 := ⟨slot, by omega⟩
  refine ⟨stageWords j, words_valid large fits band scope side j, ⟨seed_head j, ?_, seedHard j small⟩⟩
  intro run used atStage k low high
  have earlyStage : run.bounds.stage < 9 := by omega
  have same : (⟨run.bounds.stage,earlyStage⟩ : Fin 9) = j := Fin.ext atStage
  simpa only [same] using Rebate800FeeData.FirstNineActualTail.read used earlyStage low high

theorem wide_anchor6 : WideAnchor 6 Rebate800OrdinaryScan2To6.packed := by
  refine ⟨fun large fits band scope side => Rebate800OrdinaryScan2To6.state large fits band scope side, ?_⟩
  exact scanReads_hard Rebate800OrdinaryScanReads2To6.checked hard2

#print axioms first_seven_wide
#print axioms wide_anchor6

end OppermannP2.HalfTerminalQuadratic.Rebate800WideRows
