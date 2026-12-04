import OppermannP2.Analytic.AdaptivePackedPlan

/-! Checked lower and upper order choices for the first D9 pair refund. -/

namespace OppermannP2.AdaptivePairOrders

open AdaptivePackedMasks AdaptiveReplay LegendreP2.FiniteSieve.SimdWords
open private lines parseNat from OppermannP2.Analytic.AdaptiveTrace
open private runTerm from OppermannP2.Analytic.AdaptivePackedPlan

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

abbrev width : ℕ := 625

open Lean Elab Term in
private def parseRuns (raw : String) : TermElabM Expr := do
  let mut runs := #[]
  let mut length := 0
  for group in raw.splitOn "," do
    let [len, tag] := group.splitOn ":" | throwError "invalid pair orders run"
    let len ← parseNat len
    let tag ← parseNat tag
    if len = 0 then throwError "empty pair orders run"
    runs := runs.push (runTerm ⟨len, if tag = 0 then none else some (tag - 1)⟩)
    length := length + len
  if length != width then throwError "wrong pair orders width"
  Meta.mkListLit (Lean.mkConst ``Run) runs.toList

open Lean Elab Term in
elab "adaptivePairOrders% " path:str : term => do
  let ["width", "625"] :: rows ← lines path.getString | throwError "wrong pair orders header"
  let listType := mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``Run)
  let entryType := mkApp2 (Lean.mkConst ``Prod [.zero,.zero]) listType listType
  let arrayType := mkApp (Lean.mkConst ``Array [.zero]) entryType
  let entry lo hi := mkApp4 (Lean.mkConst ``Prod.mk [.zero,.zero]) listType listType lo hi
  let empty ← Meta.mkListLit (Lean.mkConst ``Run) []
  let mut plain := #[entry empty empty]
  let mut penalty := #[entry empty empty]
  for row in rows do
    let [mode, score, lo, hi] := row | throwError "wrong pair orders row"
    let score ← parseNat score
    let pair := entry (← parseRuns lo) (← parseRuns hi)
    match mode with
    | "0" =>
        if score != plain.size then throwError "out of sequence plain pair order"
        plain := plain.push pair
    | "16" =>
        if score != penalty.size then throwError "out of sequence penalized pair order"
        penalty := penalty.push pair
    | _ => throwError "unknown pair order penalty"
  if plain.size != 249 || penalty.size != 249 then throwError "incomplete pair orders"
  let plainExpr ← Meta.mkArrayLit entryType plain.toList
  let penaltyExpr ← Meta.mkArrayLit entryType penalty.toList
  return mkApp4 (Lean.mkConst ``Prod.mk [.zero,.zero]) arrayType arrayType plainExpr penaltyExpr

private def plans : Array (List Run × List Run) × Array (List Run × List Run) :=
  adaptivePairOrders% "data/first-d9-analytic-orders.tsv"

def plan (penalty16 : Bool) (v : ℕ) (up : Bool) : List Run :=
  let entry := (if penalty16 then plans.2 else plans.1)[v]?.getD ([], [])
  if up then entry.2 else entry.1

def orders (penalty16 : Bool) : Orders := ordersFromRuns (plan penalty16)

private theorem all_legal :
    ∀ penalty16 : Bool, ∀ t : Fin 248, ∀ b : Bool,
      legalRuns (t.val+1) b (plan penalty16 (t.val+1) b) = true := by
  decide +kernel

theorem plan_legal (penalty16 : Bool) {v : ℕ} (lo : 1 ≤ v) (hi : v ≤ 248) (b : Bool) :
    legalRuns v b (plan penalty16 v b) = true := by
  have checked := all_legal penalty16 ⟨v-1, by omega⟩ b
  simpa only [Nat.sub_add_cancel lo] using checked

def mask (penalty16 : Bool) (v : ℕ) (up : Bool) (wanted : Option ℕ) : ℕ :=
  orderMask width up wanted (plan penalty16 v up)

theorem masksCorrect (penalty16 : Bool) {v j : ℕ} (lo : 1 ≤ v) (hi : v ≤ 248)
    (inside : j < width) (b : Bool) (wanted : Option ℕ) :
    digit (mask penalty16 v b wanted) j =
      if choose (orders penalty16) v b j = wanted then radix-1 else 0 :=
  digit_orderMask (data := plan penalty16) (plan_legal penalty16 lo hi b) inside wanted

end OppermannP2.AdaptivePairOrders
