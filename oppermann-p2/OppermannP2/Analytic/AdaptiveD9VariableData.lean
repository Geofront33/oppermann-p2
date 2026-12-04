import OppermannP2.Analytic.WeightedFirstMarkedData
import OppermannP2.Analytic.AdaptivePairRepriced

/-! Decode numerical proposals. The marker and pair checkers validate the
actual Rosser words and directed arithmetic after parsing. -/

namespace OppermannP2.AdaptiveD9VariableData

open Lean Meta Elab Term
open WeightedFirstMarkedData (Column Cell)
open AdaptivePairRepriced (Choice)
open private lines parseNat from OppermannP2.Analytic.AdaptiveTrace
open WeightedMarkedCell (Method)

private def fieldBits : ℕ := 128

def packedCell (raw : ℕ) : Cell :=
  let field (i : ℕ) := raw >>> (fieldBits*i) &&& (((1:ℕ) <<< fieldBits)-1)
  let powers : BrunBudget.Powers := ⟨field 3,field 4,field 5,field 6⟩
  let method : Method := match field 1 with
    | 0 => .direct (field 3) (field 4)
    | 1 => .completeModulus powers
    | 2 => .completePrime powers
    | 3 => .truncateModulus (field 2) powers
    | 4 => .truncatePrime (field 2) (field 7) powers
    | _ => .early
  ⟨field 0,method,field 8⟩

def packedColumn (level last early spatial : ℕ) (rectangles : Array ℕ) : Column :=
  ⟨level,last,early,spatial,rectangles.map packedCell⟩

private def packFields (fields : List String) : TermElabM Nat := do
  let values ← fields.mapM parseNat
  unless values.all (· < (1:ℕ) <<< fieldBits) do throwError "variable marker field exceeds 128 bits"
  return values.foldr (fun a w => a ||| (w <<< fieldBits)) 0

private def markerRow (first stop : ℕ) (raw : List (List String)) : TermElabM Expr := do
  let column := Lean.mkConst ``Column
  let nat := Lean.mkConst ``Nat
  let opt := mkApp (Lean.mkConst ``Option [.zero]) column
  let empty := mkApp (Lean.mkConst ``Option.none [.zero]) column
  let n := mkRawNatLit
  let mut out := #[]
  let mut cells := #[]
  let mut bits : Array ℕ := #[]
  let mut active : Option ℕ := none
  for line in raw do
    match line with
    | ["cell", i, r, rho, kind, lag, d0, d1, d2, len, neg, word] =>
      let i ← parseNat i
      unless first + out.size ≤ i && i < stop && active.getD i = i do
        throwError "unexpected variable marker index {i}"
      active := some i
      bits := bits.push (← parseNat r)
      unless (← parseNat kind) ≤ 4 do throwError "invalid variable marker method"
      let packed ← packFields [rho,kind,lag,d0,d1,d2,len,neg,word]
      cells := cells.push (n packed)
    | ["column", i, j, last, early, _, spatial] =>
      let i ← parseNat i
      unless first + out.size ≤ i && i < stop && active.getD i = i do
        throwError "unexpected variable marker column {i}"
      let last ← parseNat last
      let early ← parseNat early
      unless early ≤ last && cells.size = last-early && bits.toList = List.Ico early last do
        throwError "nonconsecutive modulus cells at column {i}"
      while first + out.size < i do
        out := out.push empty
      let inside ← Meta.mkArrayLit nat cells.toList
      let chosen := mkApp5 (Lean.mkConst ``packedColumn) (n (← parseNat j)) (n last) (n early)
        (n (← parseNat spatial)) inside
      out := out.push (mkApp2 (Lean.mkConst ``Option.some [.zero]) column chosen)
      cells := #[]
      bits := #[]
      active := none
    | _ => throwError "malformed variable marker row"
  unless active.isNone do throwError "unclosed variable marker column"
  while first + out.size < stop do
    out := out.push empty
  Meta.mkArrayLit opt out.toList

elab "d9VariableMarkerData% " first:num ", " last:num ", " path:str : term => do
  markerRow first.getNat (last.getNat+1) (← lines path.getString)

private def densityBits : ℕ := 64

def packedChoice (p q level : ℕ) (penalty : Bool) (error spatial raw : ℕ) : Choice :=
  ⟨p,q,level,penalty,error,spatial,Array.ofFn fun i : Fin 15 =>
    let n := raw >>> ((densityBits+2)*i.val)
    ((n >>> densityBits) &&& 3,n &&& (((1:ℕ) <<< densityBits)-1))⟩

private def pairChoice (raw : List String) : TermElabM Expr := do
  let p :: q :: level :: penalty :: e :: s :: density := raw | throwError "malformed variable pair row"
  unless density.length = 15 do throwError "incomplete pair support"
  let penalty ← parseNat penalty
  unless penalty = 0 || penalty = 16 do throwError "incorrect order penalty"
  let entries ← density.mapM fun d => do
    let [tag,word] := d.splitOn "," | throwError "malformed ordinary pair density"
    let tag ← parseNat tag
    let word ← parseNat word
    unless (tag = 0 || tag = 3) && word < (1:ℕ) <<< densityBits do
      throwError "invalid ordinary pair density"
    return word ||| (tag <<< densityBits)
  let support := entries.foldr (fun w tail => w ||| (tail <<< (densityBits+2))) 0
  let n := mkRawNatLit
  return mkAppN (Lean.mkConst ``packedChoice)
    #[n (← parseNat p),n (← parseNat q),n (← parseNat level),toExpr (penalty == 16),
      n (← parseNat e),n (← parseNat s),n support]

elab "d9VariablePairData% " path:str : term => do
  let header :: rows ← lines path.getString | throwError "missing variable pair header"
  unless header.take 6 = ["p","q","level","penalty","error","spatial"] do
    throwError "unexpected variable pair header"
  Meta.mkArrayLit (Lean.mkConst ``Choice) (← rows.mapM pairChoice)

end OppermannP2.AdaptiveD9VariableData
