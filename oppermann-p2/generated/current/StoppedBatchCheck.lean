import StoppedRun
import Lean

/-! Propose intermediate stopped states with the evaluator, then check
each transition as a separate closed equality. -/

namespace OppermannP2.CoupledLattice.Packed

open Lean Meta Elab Term

private def stateLiteral (state : State) : Expr :=
  let hard := mkApp2 (mkConst ``LegendreP2.FiniteSieve.Packed.Pair.mk)
    (mkRawNatLit state.hard.a) (mkRawNatLit state.hard.b)
  let mark := mkApp2 (mkConst ``Words.mk)
    (mkRawNatLit state.mark.up) (mkRawNatLit state.mark.neg)
  mkApp3 (mkConst ``State.mk) hard mark (mkRawNatLit state.carry)

private def someState (state : Expr) : Expr :=
  mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``State) state

private def checkStep (index : ℕ) (before after : Expr) : TermElabM Expr := do
  let lhs := mkApp3 (mkConst ``stoppedRun) (mkRawNatLit index) before (mkRawNatLit 1)
  let rhs := someState after
  let type ← mkEq lhs rhs
  let proof ← mkEqRefl rhs
  let name ← mkFreshUserName `checkedStoppedStep
  let started ← IO.monoNanosNow
  withOptions (Elab.async.set · false) do
    addDecl (.thmDecl {name, levelParams := [], type, value := proof})
  IO.println s!"stopped step {index} kernel check: {((← IO.monoNanosNow)-started)/1000} microseconds"
  return mkConst name

/-- Read an expected equation with literal stage and length. The evaluator
supplies only state data, and all equalities go through the kernel. -/
elab "stoppedBatch%" : term <= expected => do
  let type ← instantiateMVars expected
  unless type.isAppOfArity ``Eq 3 && !type.hasMVar && !type.hasFVar do
    throwError "expected a closed stoppedRun endpoint equation"
  let lhs := type.getAppArgs[1]!
  let rhs := type.getAppArgs[2]!
  unless lhs.isAppOfArity ``stoppedRun 3 && rhs.isAppOfArity ``Option.some 2 do
    throwError "expected stoppedRun start seed length = some endpoint"
  let origin := lhs.getAppArgs[0]!
  let seed := lhs.getAppArgs[1]!
  let steps := lhs.getAppArgs[2]!
  let endpoint := rhs.getAppArgs[1]!
  let some start ← getNatValue? origin | throwError "expected a natural stage literal"
  let some count ← getNatValue? steps | throwError "expected a natural block-length literal"
  unless 0<count && count≤16 && start+count≤2580 do
    throwError "expected one to sixteen stopped stages within [0,2580]"
  if count=1 then
    return ← checkStep start seed endpoint

  let started ← IO.monoNanosNow
  let advance := Lean.mkConst ``advanceState
  let compute ← unsafe evalExpr (ℕ → State → Option State) (← inferType advance) advance
  let mut current ← unsafe evalExpr State (mkConst ``State) seed
  IO.println s!"stopped evaluator setup: {((← IO.monoNanosNow)-started)/1000} microseconds"
  let mut prior := seed
  let mut chain : Option Expr := none
  for i in [:count] do
    let after ← if i+1=count then
        pure endpoint
      else do
        let began ← IO.monoNanosNow
        let some result := compute (start+i) current |
          throwError "stopped evaluator rejected stage {start+i}"
        current := result
        IO.println s!"stopped step {start+i} candidate: {((← IO.monoNanosNow)-began)/1000} microseconds"
        pure (stateLiteral result)
    let receipt ← checkStep (start+i) prior after
    let combined := match chain with
      | none => receipt
      | some old =>
        mkAppN (mkConst ``stoppedRun_join)
          #[origin, mkRawNatLit i, mkRawNatLit 1, seed, prior, after, old, receipt]
    chain := some combined
    prior := after
  let some completed := chain | throwError "missing checked stopped step"
  return completed

end OppermannP2.CoupledLattice.Packed
