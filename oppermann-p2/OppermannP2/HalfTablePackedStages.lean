import OppermannP2.HalfTablePackedTrace

/-! Independent small-prime and wide-prime stages of the packed D3
recurrence. Each stage consumes a named row and exports `output` and
`checked` in its own namespace. -/

namespace OppermannP2.HalfTable.Packed

open LegendreP2 Lean Meta Elab Command
open private declareRow declareCheck someRow from OppermannP2.HalfTablePackedTrace

private def readStageRow (input : Expr) : TermElabM Rows := do
  let pair ← withTransparency .all (whnf input)
  unless pair.isAppOfArity ``Prod.mk 4 do throwError "expected a packed pair"
  let args := pair.getAppArgs
  let some lower := ProofNumeral.read? args[2]!
    | throwError "cannot decode the lower proof numeral"
  let some upper := ProofNumeral.read? args[3]!
    | throwError "cannot decode the upper proof numeral"
  return (lower, upper)

/-- Materialize consecutive checkpoints for a packed recurrence. The
executable recurrence and its quoted expression are compared by the kernel. -/
def checkStageBy (label : String) (K start count stride : ℕ) (input : Expr)
    (execute : ℕ → ℕ → Rows → Option Rows) (run : ℕ → ℕ → Expr → Expr)
    (appendProof : ℕ → ℕ → Expr → Expr → Expr → Expr → Expr → Expr) :
    TermElabM Unit := withOptions (Elab.async.set · false) do
  unless 0 < K && 0 < count && 0 < stride do
    throwError "width, step count, and stride must be positive"
  let ns ← getCurrNamespace
  let mut done := 0
  let mut row := input
  let mut value ← readStageRow input
  let mut chain ← mkEqRefl (someRow input)
  while done < count do
    let size := min stride (count-done)
    let last := done+size
    let found := execute (start+done) size value
    let some next := found | throwError "packed overflow at stage checkpoint {start+last}"
    let rowName := if last = count then "output" else s!"row{last}"
    let nextRow ← declareRow (Name.str ns rowName) next
    let rhs := someRow nextRow
    let step ← declareCheck (Name.str ns s!"step{last}") (run (start+done) size row) rhs
      (← mkEqRefl rhs)
    let proof := appendProof done size input row nextRow chain step
    let checkName := if last = count then "checked" else s!"checked{last}"
    chain ← declareCheck (Name.str ns checkName) (run start last input) rhs proof
    trace[Oppermann.packedD3] "Checked {label} endpoint {start+last}."
    done := last
    row := nextRow
    value := next

private def checkStage (wide : Bool) (K start count stride : ℕ) (input : Expr) : TermElabM Unit := do
  let N := mkRawNatLit
  let top := mkConst ``CompletePrimes.limit
  if wide then
    checkStageBy "wide" K start count stride input (runWide K)
      (fun index size r => mkApp4 (mkConst ``runWide) (N K) (N index) (N size) r)
      (fun done size initial row nextRow chain step => mkAppN (mkConst ``runWide_join)
        #[N K, N start, N done, N size, initial, row, nextRow, chain, step])
  else
    checkStageBy "small" K start count stride input (runSmall K CompletePrimes.limit)
      (fun index size r => mkApp5 (mkConst ``runSmall) (N K) top (N index) (N size) r)
      (fun done size initial row nextRow chain step => mkAppN (mkConst ``runSmall_join)
        #[N K, top, N start, N done, N size, initial, row, nextRow, chain, step])

/-- Replay `count` small groups with `start` the previous sixteenth
score. The small prime table is the one used by `replay`. -/
elab "checkPackedSmallStage% " width:num ", " start:num ", " count:num ", " stride:num
    ", " input:term : command => liftTermElabM do
  let r ← Term.elabTermAndSynthesize input (mkConst ``Rows)
  checkStage false width.getNat start.getNat count.getNat stride.getNat r

/-- Replay `count` wide groups with `start` the previous quarter
score. Consecutive stages compose by `runWide_join`. -/
elab "checkPackedWideStage% " width:num ", " start:num ", " count:num ", " stride:num
    ", " input:term : command => liftTermElabM do
  let r ← Term.elabTermAndSynthesize input (mkConst ``Rows)
  checkStage true width.getNat start.getNat count.getNat stride.getNat r

end OppermannP2.HalfTable.Packed
