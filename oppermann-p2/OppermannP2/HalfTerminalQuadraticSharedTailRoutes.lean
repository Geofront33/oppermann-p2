import OppermannP2.HalfTerminalQuadraticCompressedRoute
import OppermannP2.HalfTerminalQuadraticCompressedSchedule

/-! One route assigns all relative tail addresses to certified sieve stages. -/

namespace OppermannP2.HalfTerminalQuadratic.CompressedTail

open Lean Elab Term

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

structure TailRun where
  lower : ℕ
  upper : ℕ
  stage : ℕ
  deriving DecidableEq

elab "tailStageRuns%" : term => do
  let some sourceDir := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing tail run source directory"
  let bytes ← IO.FS.readBinFile (sourceDir / ".." /
    "data/handoff-2026-12-03/quadratic/bridge-to-d9/simple-head-and-tail/tail-stage-runs.bin")
  unless bytes.size=4*3237 do throwError "incorrect tail stage run length"
  let word (j : ℕ) := bytes[j]!.toNat+256*bytes[j+1]!.toNat
  let mut lower := 0
  let mut runs := #[]
  for j in [:3237] do
    let upper := word (4*j)
    let stage := word (4*j+2)
    runs := runs.push (mkApp3 (mkConst ``TailRun.mk) (mkRawNatLit lower) (mkRawNatLit upper) (mkRawNatLit stage))
    lower := upper
  Meta.mkListLit (mkConst ``TailRun) runs.toList

def tailRuns : List TailRun := tailStageRuns%

def TailRun.check (lower : ℕ) (run : TailRun) : Bool :=
  decide (run.lower=lower ∧ run.lower<run.upper ∧ run.upper≤22503 ∧ run.stage≤CompressedSchedule.count)

def checkRuns (lower : ℕ) : List TailRun → Bool
  | [] => lower==22503
  | run::rest => run.check lower && checkRuns run.upper rest

def checkRunsThrough (limit lower : ℕ) : List TailRun → Bool
  | [] => lower==limit
  | run::rest => decide (run.lower=lower ∧ run.lower<run.upper ∧ run.upper≤limit ∧
      run.stage≤CompressedSchedule.count) && checkRunsThrough limit run.upper rest

private theorem checkRunsThrough_default (lower : ℕ) (runs : List TailRun) :
    checkRunsThrough 22503 lower runs=checkRuns lower runs := by
  induction runs generalizing lower with
  | nil => rfl
  | cons run rest ih => simp only [checkRunsThrough,checkRuns,TailRun.check,ih]

theorem locate_run_through {runs : List TailRun} {limit lower position : ℕ}
    (checked : checkRunsThrough limit lower runs=true) (inside : lower≤position) (below : position<limit) :
    ∃ run∈runs, run.lower≤position ∧ position<run.upper ∧ run.stage≤CompressedSchedule.count := by
  induction runs generalizing lower with
  | nil =>
    have same : lower=limit := by simpa [checkRunsThrough] using checked
    omega
  | cons run rest ih =>
    simp only [checkRunsThrough,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨start,_,_,stage⟩,remaining⟩ := checked
    by_cases here : position<run.upper
    · exact ⟨run,List.mem_cons_self ..,start.trans_le inside,here,stage⟩
    · obtain ⟨other,present,theRest⟩ := ih remaining (le_of_not_gt here)
      exact ⟨other,List.mem_cons_of_mem _ present,theRest⟩

theorem tailRuns_checked : checkRuns 0 tailRuns=true := by decide +kernel

theorem route_row_tail {i : Fin 416} {k : ℕ} (tail : 8193≤k) (within : k<rowTrim i) :
    ∃ run∈tailRuns, run.lower≤referenceIndex i k ∧ referenceIndex i k<run.upper ∧
      run.stage≤CompressedSchedule.count :=
  locate_run_through ((checkRunsThrough_default 0 tailRuns).trans tailRuns_checked) (Nat.zero_le _)
    (referenceIndex_lt tail within)

#print axioms tailRuns_checked
#print axioms locate_run_through
#print axioms route_row_tail

end OppermannP2.HalfTerminalQuadratic.CompressedTail
