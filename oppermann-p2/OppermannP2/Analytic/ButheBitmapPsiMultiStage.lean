import OppermannP2.Analytic.ButheBitmapPsiStaging

/-! Generate a chain of independently checked ψ stages from a single range. -/

namespace OppermannP2.ButheTransfer

set_option compiler.relaxedMetaCheck true

/- Numbers produced by the elaborator are candidates. Each emitted declaration
calls the existing packed kernel checker, including the segmented sieve steps. -/
open Lean Elab Command in
elab "checkedPsiStages" finalState:ident finalProof:ident " after " startState:ident startProof:ident
    lo:num low:num high:num " through " hi:num " slice " slice:num " row " row:num " fuel " fuel:num : command => do
  let num (n : ℕ) : TSyntax `num := ⟨Syntax.mkNumLit (toString n)⟩
  let step := slice.getNat
  let finish := hi.getNat
  if step = 0 then throwErrorAt slice "A ψ stage slice must be positive"
  if row.getNat = 0 ∨ 1024 ≤ row.getNat then
    throwErrorAt row "A packed ψ row length must be between 1 and 1023"
  if finish ≤ lo.getNat then throwErrorAt hi "A ψ stage must advance the starting carry"
  let startCheck := mkIdentFrom finalState (finalState.getId.appendAfter "_seed_checked")
  elabCommand (← `(private theorem $startCheck : $startState = ⟨$lo, $low, $high⟩ := by
    decide +kernel))
  let mut carry : GapPsiState := ⟨lo.getNat, low.getNat, high.getNat⟩
  let mut input := startState
  let mut inputProof := startProof
  let mut rowsTotal := 0
  let mut properTotal := 0
  let stages := (finish - carry.site + step - 1) / step
  for index in [0:stages] do
    let endSite := min finish (carry.site + step)
    let some (out, rows, proper) := summarizePsiStage carry.site endSite row.getNat fuel.getNat carry
      | throwError "The ψ stage proposal did not reach {endSite} from {carry.site}"
    let tag := "_slice" ++ toString (index + 1)
    let state := if endSite = finish then finalState
      else mkIdentFrom finalState (finalState.getId.appendAfter tag)
    let verified := if endSite = finish then finalProof
      else mkIdentFrom finalProof (finalProof.getId.appendAfter tag)
    let left := num carry.site
    let right := num endSite
    let lowIn := num carry.low
    let highIn := num carry.high
    let lowOut := num out.low
    let highOut := num out.high
    let rowCount := num rows
    let properCount := num proper
    elabCommand (← `(checkedPsiStage $state $verified after $input $inputProof
      $left $right $row $fuel $lowIn $highIn $lowOut $highOut $rowCount $properCount))
    carry := out
    input := state
    inputProof := verified
    rowsTotal := rowsTotal + rows
    properTotal := properTotal + proper
  logInfoAt finalProof m!"Checked {stages} ψ slices, {rowsTotal} rows ({properTotal} proper) through {carry.site}"

end OppermannP2.ButheTransfer
