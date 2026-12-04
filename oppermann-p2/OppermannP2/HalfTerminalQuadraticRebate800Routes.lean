import OppermannP2.HalfTerminalQuadraticRebate800Budget
import OppermannP2.HalfTerminalQuadraticSharedTailRoutes

/-! One tail route on absolute physical addresses serves both row widths. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Routes

open Lean Elab Term
open Rebate800Budget (rowLo rowHi trimAt row_bounds)
open Rebate800Schedule (count level level_bound recordedStage recordedStage_le)
open CompressedTail (TailRun checkRunsThrough locate_run_through)

set_option Elab.async false
set_option maxRecDepth 55000
set_option maxHeartbeats 0

structure Run where
  bounds : TailRun
  offset : ℕ

private def readRuns (file : String) (expected : ℕ) : TermElabM Expr := do
  let some root := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing tail route source directory"
  let path := root / ".." / "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase" / file
  let bytes ← IO.FS.readBinFile path
  unless bytes.size=6*expected do throwError "incorrect number of rebate-800 tail runs"
  let word (j : ℕ) := bytes[j]!.toNat+256*bytes[j+1]!.toNat
  let mut lower := 0
  let mut runs := #[]
  for j in [:expected] do
    let upper := word (6*j)
    let stage := word (6*j+2)
    let offset := word (6*j+4)
    let bounds := mkApp3 (mkConst ``TailRun.mk) (mkRawNatLit lower) (mkRawNatLit upper) (mkRawNatLit stage)
    runs := runs.push (mkApp2 (mkConst ``Run.mk) bounds (mkRawNatLit offset))
    lower := upper
  Meta.mkListLit (mkConst ``Run) runs.toList

elab "rebate800Runs%" : term => readRuns "common-tail-runs.bin" 2459

elab "rebate800TailRuns% " file:str ", " expected:num : term => readRuns file.getString expected.getNat

def runs : List Run := rebate800Runs%

private theorem closed : checkRunsThrough 22706 0 (runs.map Run.bounds)=true := by decide +kernel

private theorem parameters_checked :
    runs.all (fun run => decide (run.bounds.stage≤count ∧ run.offset≤512))=true := by decide +kernel

theorem parameters {run : Run} (used : run∈runs) : run.bounds.stage≤count ∧ run.offset≤512 :=
  of_decide_eq_true (List.all_eq_true.mp parameters_checked run used)

def index (i : Fin 544) (k : ℕ) : ℕ := feeAddress (rowLo i) k 0-10435

theorem geometry {i : Fin 544} {k offset : ℕ} (tail : 8193≤k) (inside : k<trimAt i) :
    index i k<22706 ∧ 10435+index i k+offset=feeAddress (rowLo i) k offset := by
  obtain ⟨_,_,_,span⟩ := row_bounds i
  have start : rowLo i≤31295 := by
    have within := i.isLt
    unfold rowLo
    split_ifs <;> omega
  unfold index feeAddress
  unfold trimAt at inside
  omega

theorem locate_with {route : List Run} {i : Fin 544} {k : ℕ}
    (covered : checkRunsThrough 22706 0 (route.map Run.bounds)=true)
    (limits : ∀ run ∈ route, run.bounds.stage≤count ∧ run.offset≤512)
    (tail : 8193≤k) (inside : k<trimAt i) :
    ∃ run ∈ route, run.bounds.lower ≤ index i k ∧ index i k < run.bounds.upper ∧
      run.bounds.stage ≤ count ∧ level (recordedStage run.bounds.stage) ≤ k ∧ run.offset ≤ 512 := by
  obtain ⟨bounds,present,first,last,_⟩ :=
    locate_run_through covered (Nat.zero_le _) (geometry (offset:=0) tail inside).1
  obtain ⟨run,used,rfl⟩ := List.mem_map.mp present
  have bounds := limits run used
  have score := level_bound ((recordedStage_le _).trans bounds.1)
  exact ⟨run,used,first,last,bounds.1,score.trans tail,bounds.2⟩

theorem locate {i : Fin 544} {k : ℕ} (tail : 8193≤k) (inside : k<trimAt i) :
    ∃ run ∈ runs, run.bounds.lower ≤ index i k ∧ index i k < run.bounds.upper ∧
      run.bounds.stage ≤ count ∧ level (recordedStage run.bounds.stage) ≤ k ∧ run.offset ≤ 512 :=
  locate_with closed (fun _ used => parameters used) tail inside

/-- The two widths use the same stored mark and hard word at a shared route address. -/
theorem widen_offer (words : TerminalWords) (address offset : ℕ) :
    rawOffer words address (4+offset)=rawOffer words address (1+offset)+3*words.hard.pos address := by
  simpa only [show 4+offset=(1+offset)+3 by omega,show ((3:ℕ):ℤ)=3 by decide] using
    rawOffer_add_span words address (1+offset) 3

#print axioms parameters
#print axioms locate_with
#print axioms locate
#print axioms widen_offer

end OppermannP2.HalfTerminalQuadratic.Rebate800Routes
