import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryReplay
import OppermannP2.FiniteTerminalHard.Through1600

/-! Packed hard words agree with the hard projection of the ordinary replay. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial

open LegendreP2 LegendreP2.FiniteSieve
open FiniteSieve.Packed (Pair)
open Rebate800Schedule (group certified active recordedStage)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000
attribute [local irreducible] step Rebate.advanceOrdinaryTwo

abbrev HardAgrees (j : ℕ) (words : Pair) : Prop :=
  Simd.Agrees Simd.words terminalHigh (ordinaryReplay j).hard words

theorem ordinaryHard_seed : HardAgrees 0 HardReplay.Through1600.output := by
  intro s live
  rw [ordinaryReplay.eq_1]
  exact HardReplay.page_read HardReplay.pages_checked live

theorem ordinaryHard_step {j : ℕ} {before result : Pair} (used : active j)
    (known : HardAgrees j before)
    (checked : Simd.stage HardReplay.ops terminalHigh (group j) before = some result) :
    HardAgrees (j+1) result := by
  rw [HardReplay.ops_eq, Simd.leanWords_eq] at checked
  have output := Simd.stage_agrees Simd.words_correct (certified j).score_pos known checked
  have latest : recordedStage j = j := Nat.findGreatest_eq used
  intro s live
  obtain ⟨packedPos, packedNeg⟩ := output s live
  obtain ⟨readPos, readNeg⟩ := Rebate.ordinaryHard_at Grid.Q terminalHigh (group j) (ordinaryReplay j).hard live
  rw [ordinaryReplay.eq_2, latest]
  simp only [Rebate.advanceOrdinaryTwo, Rebate.advanceWithOffers]
  exact ⟨readPos.symm.trans packedPos, readNeg.symm.trans packedNeg⟩

theorem exact_group {j : ℕ} (early : j < 1216) : group j = HardReplay.group (1600+j) := by
  have next : j+1 ≤ 1216 := by omega
  have before : j < 1312 := by omega
  simp only [Rebate800Schedule.group, ite_eq_left before, CompressedSchedule.group, ite_eq_left early,
    CompressedSchedule.cutAt, ite_eq_left early.le, ite_eq_left next, HardReplay.group, Nat.add_assoc]

theorem ordinaryHard_scan {first length : ℕ} {before result : Pair} (early : first+length ≤ 1216)
    (activePrefix : ∀ j ≤ first+length, active j) (known : HardAgrees first before)
    (checked : HardReplay.scan (1600+first) length before = some result) :
    HardAgrees (first+length) result := by
  induction length generalizing result with
  | zero =>
    change some before = some result at checked
    obtain rfl := Option.some.inj checked
    exact known
  | succ len ih =>
    rw [HardReplay.scan, Option.bind_eq_some_iff] at checked
    obtain ⟨middle, visited, transfer⟩ := checked
    have pref : first+len ≤ first+(len+1) := by omega
    have earlier := ih (pref.trans early) (fun j used => activePrefix j (used.trans pref)) visited
    have groupEq := exact_group (show first+len < 1216 by omega)
    rw [Nat.add_assoc, ←groupEq] at transfer
    exact ordinaryHard_step (activePrefix _ pref) earlier transfer

#print axioms ordinaryHard_step
#print axioms ordinaryHard_scan

end OppermannP2.HalfTerminalQuadratic.Rebate800Initial
