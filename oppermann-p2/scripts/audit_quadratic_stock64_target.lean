import OppermannP2.Analytic.Stock64BridgeCounts
import Lean.Util.FoldConsts

open Lean Elab Command OppermannP2
open HalfTerminalQuadratic.ExtendedCover
open HalfTerminalQuadratic.ExtendedCover.Stock64

#check (oppermann_p2_stock64 : Target)
#check (row_count : rows.length = 99)
#check rowAt_cover
#print axioms OppermannP2.oppermann_p2_stock64
#print axioms OppermannP2.stock64_bridge_p2_count
#print axioms OppermannP2.stock64_bridge_wheel_count

example : LegendreP2.Grid.Q = 2^43 := rfl

example : (List.zipWith (fun a b => decide (a.hi = b.lo)) rows (rows.drop 1)).all id = true := by
  decide +kernel

run_cmd do
  let links := [(``oppermann_p2_stock64, ``stock64_target),
    (``stock64_target, ``target_of_archived_prefix_charge),
    (``target_of_archived_prefix_charge, ``target_of_stock_bands),
    (``target_of_stock_bands, ``target_of_quotes_with_budget),
    (``target_of_quotes_with_budget, ``holdsAt_of_quotes_with_budget),
    (``holdsAt_of_quotes_with_budget, ``rowAt_cover)]
  for (source, dependency) in links do
    let some value := (← getConstInfo source).value? (allowOpaque := true)
      | throwError "missing proof body for {source}"
    unless value.getUsedConstantsAsSet.contains dependency do
      throwError "missing verified dependency {source} → {dependency}"
  let loaded := (← getEnv).header.moduleNames
  for legacy in [`OppermannP2.HalfTerminalQuadraticRebate800CheckpointBudget,
      `OppermannP2.HalfTerminalQuadraticRebate800WideBudget] do
    if loaded.contains legacy then
      throwError "unexpected legacy row ledger {legacy}"
  logInfo "Final theorem selects one of 99 height rows. Legacy wide row ledgers are absent."
