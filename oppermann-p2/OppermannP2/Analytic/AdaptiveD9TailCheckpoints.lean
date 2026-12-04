import OppermannP2.Analytic.AdaptivePackedCheckpoint

/-! Extend a saved adaptive replay and emit independently checked endpoints. -/

namespace OppermannP2.AdaptiveD9TailCheckpoints

open Lean Meta Elab Command
open HalfTable.Packed (Rows)
open AdaptivePackedStep (Masks Output)
open AdaptivePackedAdvance (advance advance_join)
open LegendreP2.ProofNumeral (read?)
open private declareRow declareCheck from OppermannP2.Analytic.AdaptivePackedCheckpoint

/-- The input is a checked station at `start`. Each numerical step in the
new range is checked by the kernel before composing its endpoint theorem. -/
elab "checkD9Tail% " width:num ", " start:num ", " stop:num ", " stride:num ", "
    masks:term ", " coeff:term ", " kind:term ", " input:term : command => liftTermElabM do
  let width := width.getNat
  let start := start.getNat
  let stop := stop.getNat
  let stride := stride.getNat
  unless 0 < width && start < stop && 0 < stride do throwError "invalid replay dimensions"
  let base ← getCurrNamespace
  let n := mkRawNatLit
  let unary := mkArrow (mkConst ``Nat)
  let masksType ← unary (mkConst ``Masks)
  let kindType ← unary (mkConst ``Output)
  let coeffType := mkConst ``AdaptiveProfiles.Coefficients
  let masks ← Term.elabTermAndSynthesize masks masksType
  let coeff ← Term.elabTermAndSynthesize coeff coeffType
  let kind ← Term.elabTermAndSynthesize kind kindType
  let input ← Term.elabTermAndSynthesize input (mkConst ``Rows)
  let maskValue ← unsafe evalExpr (ℕ → Masks) masksType masks
  let coeffValue ← unsafe evalExpr AdaptiveProfiles.Coefficients coeffType coeff
  let kindValue ← unsafe evalExpr (ℕ → Output) kindType kind
  let pair ← withTransparency .all (whnf input)
  unless pair.isAppOfArity ``Prod.mk 4 do throwError "expected a packed pair"
  let args := pair.getAppArgs
  let some lower := read? args[2]! | throwError "cannot decode the lower checkpoint"
  let some upper := read? args[3]! | throwError "cannot decode the upper checkpoint"
  let mut value : Rows := (lower, upper)
  let run := fun begin count row =>
    mkAppN (mkConst ``advance) #[n width, masks, coeff, kind, n begin, n count, row]
  let someRow := fun row => mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Rows) row
  let mut row := input
  let mut chain ← mkEqRefl (someRow input)
  let mut done := start
  while done < stop do
    let count := min stride (stop-done)
    let last := done+count
    let some next := advance width maskValue coeffValue kindValue done count value
      | throwError "packed adaptive overflow before score {last}"
    let nextRow ← declareRow (.str base s!"row{last}") next
    let check ← declareCheck (.str base s!"step{last}") (run done count row) (someRow nextRow)
      (← mkEqRefl (someRow nextRow))
    let proof := mkAppN (mkConst ``advance_join)
      #[n width, masks, coeff, kind, n start, n (done-start), n count, input, row, nextRow, chain, check]
    chain ← declareCheck (.str base s!"through{last}") (run start (last-start) input) (someRow nextRow) proof
    trace[Oppermann.packedAdaptive] "Checked adaptive scores {done+1} through {last}."
    row := nextRow
    value := next
    done := last
  discard <| declareCheck (.str base "tail_checked") (run start (stop-start) input) (someRow row) chain

end OppermannP2.AdaptiveD9TailCheckpoints
