import OppermannP2.Analytic.AdaptivePackedAdvance
import LegendreP2.ProofNumeral

/-! The evaluator proposes packed checkpoints. Every step equality below
is independently submitted to the kernel as equality by reflexivity. -/

namespace OppermannP2.AdaptivePackedCheckpoint

open Lean Meta Elab Command
open HalfTable.Packed (Rows)
open AdaptivePackedStep (Masks Output)
open AdaptivePackedAdvance (advance advance_join)
open LegendreP2.ProofNumeral (encodeWith fingerprintedLeaf)

private def declareRow (name : Name) (value : Rows) : TermElabM Expr := do
  let nat := mkConst ``Nat
  let word := fun n => encodeWith n 2048 fingerprintedLeaf
  let pair := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) nat nat (word value.1) (word value.2)
  addDecl (forceExpose := true) (.defnDecl {
    name, type := mkConst ``Rows, value := pair, levelParams := [],
    hints := .regular 1, safety := .safe })
  return mkConst name

private def declareCheck (name : Name) (lhs rhs proof : Expr) : TermElabM Expr := do
  addDecl (.thmDecl {name, type := ← mkEq lhs rhs, value := proof, levelParams := []})
  return mkConst name

initialize registerTraceClass `Oppermann.packedAdaptive

/-- Kernel-check a packed replay starting at score zero. The supplied seed
and word functions are Lean terms. The stride bounds each conversion. -/
elab "checkAdaptivePacked% " columns:num ", " steps:num ", " stride:num ", "
    masks:term ", " coeff:term ", " kind:term ", " input:term : command => liftTermElabM do
  let width := columns.getNat
  let steps := steps.getNat
  let stride := stride.getNat
  unless 0 < width && 0 < stride do throwError "width and stride must be positive"
  let ns ← getCurrNamespace
  let name := fun s : String => Name.str ns s
  let n := mkRawNatLit
  let nat := mkConst ``Nat
  let unary := fun ty => mkArrow nat ty
  let masksType ← unary (mkConst ``Masks)
  let coeffType := mkConst ``AdaptiveProfiles.Coefficients
  let kindType ← unary (mkConst ``Output)
  let masks ← Term.elabTermAndSynthesize masks masksType
  let coeff ← Term.elabTermAndSynthesize coeff coeffType
  let kind ← Term.elabTermAndSynthesize kind kindType
  let input ← Term.elabTermAndSynthesize input (mkConst ``Rows)
  let maskValue ← unsafe evalExpr (ℕ → Masks) masksType masks
  let coeffValue ← unsafe evalExpr AdaptiveProfiles.Coefficients coeffType coeff
  let kindValue ← unsafe evalExpr (ℕ → Output) kindType kind
  let mut value ← unsafe evalExpr Rows (mkConst ``Rows) input
  let run := fun start count row =>
    mkAppN (mkConst ``advance) #[n width, masks, coeff, kind, n start, n count, row]
  let someRow := fun row => mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Rows) row
  let mut row := input
  let mut chain ← mkEqRefl (someRow input)
  let mut done := 0
  while done < steps do
    let count := min stride (steps-done)
    let last := done+count
    let some next := advance width maskValue coeffValue kindValue done count value
      | throwError "packed adaptive overflow before score {last}"
    let nextRow ← declareRow (name s!"row{last}") next
    let check ← declareCheck (name s!"step{last}") (run done count row) (someRow nextRow)
      (← mkEqRefl (someRow nextRow))
    let proof := mkAppN (mkConst ``advance_join)
      #[n width, masks, coeff, kind, n 0, n done, n count, input, row, nextRow, chain, check]
    chain ← declareCheck (name s!"through{last}") (run 0 last input) (someRow nextRow) proof
    trace[Oppermann.packedAdaptive] "Checked adaptive scores {done+1} through {last}."
    row := nextRow
    value := next
    done := last
  discard <| declareCheck (name "replay_checked") (run 0 steps input) (someRow row) chain

end OppermannP2.AdaptivePackedCheckpoint
