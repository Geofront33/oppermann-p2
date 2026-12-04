import OppermannP2.Analytic.AdaptiveReplay

/-! Read an untrusted table of proposed orders and directed error checkpoints.
The resulting terms contain only numerals. Changing the file cannot bypass
a checked equality for the replayed integer tables. -/

namespace OppermannP2.AdaptiveTrace

open AdaptiveReplay

/-- The archive stores one five-bit tag per level, with tag zero for the
default choice and tag (j+1) for the proposed order j. -/
def ordersFromWords (words : Array (ℕ×ℕ)) : Orders := fun v up j =>
  let row := words[v]?.getD (0,0)
  let bits := if up then row.2 else row.1
  let tag := (bits >>> (5*j)) % 32
  if tag = 0 then none else some (tag-1)

open Lean Elab Term

private def parseNat (word : String) : TermElabM Nat :=
  match word.toNat? with
  | some n => pure n
  | none => throwError "expected a natural number in the adaptive trace"

private def lines (path : String) : TermElabM (List (List String)) := do
  let data ← IO.FS.readFile (System.FilePath.mk path)
  return ((data.splitOn "\n").filter (!·.isEmpty)).map (fun s => s.splitOn "\t")

private def mkPairNat (a b : Expr) (type : Expr) : Expr :=
  mkApp4 (Lean.mkConst ``Prod.mk [Level.zero,Level.zero]) type type a b

/-- Import the literal five-bit proposal words. -/
elab "adaptiveOrders% " path:str : term => do
  let rows ← lines path.getString
  let nat := Lean.mkConst ``Nat
  let pair := mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) nat nat
  let mut words := #[mkPairNat (mkNatLit 0) (mkNatLit 0) nat]
  for row in rows do
    match row with
    | ["orders", v, lo, hi] =>
        let score ← parseNat v
        if score != words.size then
          throwError "adaptive trace orders must be consecutive from score one"
        words := words.push (mkPairNat (mkNatLit (← parseNat lo)) (mkNatLit (← parseNat hi)) nat)
    | _ => pure ()
  if words.size ≤ 1 then throwError "no order data in adaptive trace"
  return mkApp (Lean.mkConst ``ordersFromWords) (← Meta.mkArrayLit pair words.toList)

/-- Import one literal checkpoint of the two error lanes. -/
elab "adaptiveCheckpoint% " path:str score:num : term => do
  let rows ← lines path.getString
  let mut lower := none
  let mut upper := none
  for row in rows do
    match row with
    | "checkpoint" :: v :: sign :: words =>
        if (← parseNat v) == score.getNat then
          let lane ← words.toArray.mapM (fun word => mkNatLit <$> parseNat word)
          if sign == "0" && lower.isNone then
            lower := some lane
          else if sign == "1" && upper.isNone then
            upper := some lane
          else
            throwError "adaptive checkpoint must have exactly one lane per direction"
    | _ => pure ()
  let some l := lower | throwError "adaptive checkpoint is missing its lower lane"
  let some h := upper | throwError "adaptive checkpoint is missing its upper lane"
  if l.size != h.size then throwError "adaptive checkpoint has incompatible lane widths"
  let nat := Lean.mkConst ``Nat
  return mkPairNat (← Meta.mkArrayLit nat l.toList) (← Meta.mkArrayLit nat h.toList)
    (mkApp (Lean.mkConst ``Array [Level.zero]) nat)

end OppermannP2.AdaptiveTrace
