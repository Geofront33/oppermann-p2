import OppermannP2.FiniteTerminalHead.FirstNineActualBands
import OppermannP2.HalfTerminalQuadraticRebate800CommonTail
import OppermannP2.HalfTerminalQuadraticRebate800SeedQuotes

namespace OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.FirstNineActualTail

open Rebate800RightEndpoints.FirstNineActualBands (stageWords)
open Rebate800Initial (initial seed_wide_bound seed_unit_bound)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

private theorem seed_bound {j : ℕ} (lo : 19852≤j) (hi : j<22706) :
    let address := 10435+j
    rawOffer initial address 1 ≤ commonTailCap 25000 j (initial.hard.pos address) := by
  have address : 10435+j=30287+(j-19852) := by omega
  have wide : j-131=19721+(j-19852) := by omega
  have unit : j=19852+(j-19852) := by omega
  have roomWide : rawOffer initial (10435+j) 4 ≤ (Wide.raw (j-131)+29108*25000 : ℕ) := by
    rw [address,wide]
    exact (seed_wide_bound (by omega)).trans (by exact_mod_cast Nat.le_add_right _ _)
  have widen : rawOffer initial (10435+j) 4 =
      rawOffer initial (10435+j) 1 + 3*initial.hard.pos (10435+j) := by
    simpa only [Nat.add_zero] using Rebate800Routes.widen_offer initial (10435+j) 0
  rw [widen] at roomWide
  have narrowWide := le_sub_iff_add_le.mpr roomWide
  dsimp only [commonTailCap]
  rw [ite_eq_left (show 131≤j ∧ j<22706 by omega)]
  by_cases inside : j<22703
  · refine (ite_eq_left inside).symm ▸ le_min ?_ narrowWide
    conv_rhs => rw [unit]
    rw [address]
    exact (seed_unit_bound (by omega)).trans (by exact_mod_cast Nat.le_add_right _ _)
  · simpa only [ite_eq_right inside] using narrowWide

private theorem stage_checked (stage : Fin 9) :
    stage.val=0 ∨ checkCommonTailRange 25000 (19852-3*stage.val) 3 0 (stageWords stage) = true := by
  fin_cases stage <;> decide +kernel

private def checkEarlyRoute (run : Rebate800Routes.Run) : Bool :=
  decide (run.bounds.stage < 9 →
    run.offset=0 ∧ run.bounds.lower=19852-3*run.bounds.stage ∧
    run.bounds.upper=(if run.bounds.stage=0 then 22706 else run.bounds.lower+3))

private theorem early_routes : Rebate800OrdinaryTwoRoutes.runs.all checkEarlyRoute=true := by decide +kernel

theorem read {run : Rebate800Routes.Run} (used : run ∈ Rebate800OrdinaryTwoRoutes.runs)
    (stage : run.bounds.stage<9) {j : ℕ} (lo : run.bounds.lower≤j) (hi : j<run.bounds.upper) :
    let words := stageWords ⟨run.bounds.stage,stage⟩
    let address := 10435+j+run.offset
    rawOffer words address (1+run.offset) ≤ commonTailCap 25000 j (words.hard.pos address) := by
  have limits : run.bounds.stage < 9 →
      run.offset=0 ∧ run.bounds.lower=19852-3*run.bounds.stage ∧
      run.bounds.upper=(if run.bounds.stage=0 then 22706 else run.bounds.lower+3) :=
    of_decide_eq_true (List.all_eq_true.mp early_routes run used)
  obtain ⟨off, first, last⟩ := limits stage
  simp only [off, Nat.add_zero]
  by_cases seed : run.bounds.stage=0
  · have words : stageWords ⟨run.bounds.stage,stage⟩=initial := by simp [stageWords, seed]
    rw [words]
    rw [seed] at first last
    exact seed_bound (by omega) (by rw [ite_eq_left rfl] at last; omega)
  · have checked := (stage_checked ⟨run.bounds.stage,stage⟩).resolve_left seed
    change checkCommonTailRange 25000 (19852-3*run.bounds.stage) 3 0 (stageWords ⟨run.bounds.stage,stage⟩) = true at checked
    rw [ite_eq_right seed] at last
    simpa only [Nat.add_zero] using
      commonTailAt_of_checked_range checked (by omega : 19852-3*run.bounds.stage≤j) (by omega)

#print axioms read

end OppermannP2.HalfTerminalQuadratic.Rebate800FeeData.FirstNineActualTail
