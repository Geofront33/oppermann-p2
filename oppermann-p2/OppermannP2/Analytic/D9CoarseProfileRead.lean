import OppermannP2.Analytic.D9CoarseProfile
import LegendreP2.ProofNumeral

/-! Read physical support words from the conclusion of a checked profile step. -/

namespace OppermannP2.D9CoarseProfile

open Lean Meta Elab Term Command
open LegendreP2.Rosser.Groups.VectorWords
open LegendreP2.Rosser.Groups.ModelBank

private def certifiedWords (id : Syntax) : TermElabM Expr := do
  let name ← realizeGlobalConstNoOverloadWithInfo id
  let info ← getConstInfo name
  let some (_, _, rhs) := info.type.eq?
    | throwErrorAt id "expected a checked profile equality"
  unless rhs.isAppOfArity ``Option.some 2 do
    throwErrorAt id "expected a successful profile step"
  return rhs.appArg!

elab "coarseProfileWords% " checked:ident : term =>
  certifiedWords checked

elab "coarseUpperLane% " checked:ident : term => do
  let fields := (← certifiedWords checked).getAppArgs
  let some upper := fields[1]?.bind LegendreP2.ProofNumeral.read?
    | throwErrorAt checked "expected a literal upper profile lane"
  return mkRawNatLit upper

/-- The kernel checks the conversion from the initial literal in a step proof
to the named profile seed used by the soundness theorem. -/
elab "quoteCoarsePrefix% " name:ident checked:ident : command =>
  liftTermElabM do
    let source ← realizeGlobalConstNoOverloadWithInfo checked
    let info ← getConstInfo source
    let some (_, lhs, rhs) := info.type.eq?
      | throwErrorAt checked "expected a checked profile equality"
    unless lhs.isAppOfArity ``LegendreP2.Rosser.Groups.ModelBank.segment 5 do
      throwErrorAt checked "expected a checked profile segment"
    let args := lhs.getAppArgs
    unless args[2]! == mkNatLit 0 do
      throwErrorAt checked "expected a segment starting at score zero"
    let levels := mkApp (mkConst ``Parameters.levels) args[0]!
    let seed := mkApp2 (mkConst ``initial) levels args[1]!
    let lhs := mkAppN (mkConst ``LegendreP2.Rosser.Groups.ModelBank.segment)
      #[args[0]!,args[1]!,args[2]!,seed,args[4]!]
    let type ← mkEq lhs rhs
    let name := (← getCurrNamespace) ++ name.getId
    addDecl (.thmDecl { name, type, value := mkConst source, levelParams := [] })

/-- Export a numerical view for constructing proposed charges. The proof
still uses the original words and checks each quoted charge. -/
elab "exportCoarseProfile% " checked:ident count:num path:str : command =>
  liftTermElabM do
    let fields := (← certifiedWords checked).getAppArgs
    let some lower := fields[0]?.bind LegendreP2.ProofNumeral.read?
      | throwErrorAt checked "expected a literal lower profile lane"
    let some upper := fields[1]?.bind LegendreP2.ProofNumeral.read?
      | throwErrorAt checked "expected a literal upper profile lane"
    let levels := count.getNat
    let words : Words := ⟨lower, upper⟩
    let rows := (List.range levels).map fun level => toString (words.cell levels true level)
    IO.FS.writeFile path.getString (String.intercalate "\n" rows ++ "\n")

end OppermannP2.D9CoarseProfile
