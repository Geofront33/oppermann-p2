import OppermannP2.HalfTerminalQuadraticRebate800Routes

/-! The ordinary and order-two occupancy sieve reads both row widths on one absolute tail route. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryTwoRoutes

open Rebate800Budget (trimAt)
open Rebate800Schedule (count level recordedStage)
open Rebate800Routes (Run index locate_with)
open CompressedTail (checkRunsThrough)

set_option Elab.async false
set_option maxRecDepth 55000
set_option maxHeartbeats 0

def runs : List Run := rebate800TailRuns% "ordinary-two/common-tail-runs.bin", 2456

private theorem closed : checkRunsThrough 22706 0 (runs.map Run.bounds)=true := by decide +kernel

private theorem parameters_checked :
    runs.all (fun run => decide (run.bounds.stage≤count ∧ run.offset≤512))=true := by decide +kernel

theorem parameters {run : Run} (used : run∈runs) : run.bounds.stage≤count ∧ run.offset≤512 :=
  of_decide_eq_true (List.all_eq_true.mp parameters_checked run used)

theorem locate {i : Fin 544} {k : ℕ} (tail : 8193≤k) (inside : k<trimAt i) :
    ∃ run ∈ runs, run.bounds.lower ≤ index i k ∧ index i k < run.bounds.upper ∧
      run.bounds.stage ≤ count ∧ level (recordedStage run.bounds.stage) ≤ k ∧ run.offset ≤ 512 :=
  locate_with closed (fun _ used => parameters used) tail inside

#print axioms closed
#print axioms parameters
#print axioms locate

end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryTwoRoutes
