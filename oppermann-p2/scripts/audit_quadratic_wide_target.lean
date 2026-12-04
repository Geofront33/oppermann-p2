import OppermannP2.Analytic.VerifiedWide174Target
import Lean.Util.FoldConsts

open Lean Elab Command
open OppermannP2 HalfTerminalQuadratic.Rebate800WideRows

#check (oppermann_p2_wide174 : Target)
#check (checkpointRow_count : checkpointRows.length = 174)
#check (wideStages_verified : WideCoveredStages 25000 0 2337)
#check (verifiedHeadQuotes : HeadQuoted 1600 8193)
#print axioms oppermann_p2_wide174

run_cmd do
  let declaration ← getConstInfo ``oppermann_p2_wide174
  let some proof := declaration.value? (allowOpaque := true)
    | throwError "missing proof for the 174-row theorem"
  unless proof.getAppFn.isConstOf ``target_of_wide_stage_receipts do
    throwError "the 174-row theorem does not use the wide-row bridge"
  let args := proof.getAppArgs
  unless args.size == 2 && args[0]!.getUsedConstantsAsSet.contains ``wideStages_verified &&
      args[1]!.getUsedConstantsAsSet.contains ``verifiedHeadQuotes do
    throwError "the 174-row theorem does not apply both complete wide-row certificates"
  logInfo "The 174-row theorem applies the wide stage and head certificates to the complete bridge."
