import OppermannP2.Analytic.AdaptivePairOrders

/-! Rosser order proposals for 1001 marked levels and the pair suffix
beyond score 248. Each run is checked for parity and available level. -/

namespace OppermannP2.AdaptiveD9VariableOrders

open AdaptivePackedMasks AdaptiveReplay LegendreP2.FiniteSieve.SimdWords
open private lines parseNat from OppermannP2.Analytic.AdaptiveTrace
open private runTerm from OppermannP2.Analytic.AdaptivePackedPlan

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

abbrev Bank := Array (List Run × List Run)

open Lean Elab Term in
private def parseRuns (width : ℕ) (raw : String) : TermElabM Expr := do
  let mut runs := #[]
  let mut length := 0
  for group in raw.splitOn "," do
    let [len, tag] := group.splitOn ":" | throwError "invalid order run"
    let len ← parseNat len
    let tag ← parseNat tag
    unless 0 < len && tag ≤ 18 do throwError "invalid order run value"
    runs := runs.push (runTerm ⟨len, if tag = 0 then none else some (tag-1)⟩)
    length := length + len
  unless length = width do throwError "wrong order width"
  Meta.mkListLit (Lean.mkConst ``Run) runs.toList

open Lean Elab Term in
elab "d9OrderBank% " width:num ", " first:num ", " last:num ", " path:str : term => do
  let width := width.getNat
  let first := first.getNat
  let last := last.getNat
  let ["orders", w, lo, hi] :: rows ← lines path.getString | throwError "missing order bank header"
  let header ← (·, ·, ·) <$> parseNat w <*> parseNat lo <*> parseNat hi
  unless header = (width, first, last) do throwError "wrong order bank dimensions"
  let listType := mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``Run)
  let rowType := mkApp2 (Lean.mkConst ``Prod [.zero,.zero]) listType listType
  let pair := fun l u => mkApp4 (Lean.mkConst ``Prod.mk [.zero,.zero]) listType listType l u
  let mut bank := #[]
  for row in rows do
    let [v, lo, hi] := row | throwError "invalid order row"
    unless (← parseNat v) = first + bank.size do throwError "out-of-order score"
    bank := bank.push (pair (← parseRuns width lo) (← parseRuns width hi))
  unless first + bank.size = last+1 do throwError "incomplete order bank"
  Meta.mkArrayLit rowType bank.toList

private def get (data : Bank) (first v : ℕ) (up : Bool) : List Run :=
  let row := data[v-first]?.getD ([], [])
  if up then row.2 else row.1

namespace Marker

abbrev width : ℕ := 1001
abbrev last : ℕ := 215

private def bank : Bank := d9OrderBank% 1001, 1, 215, "data/d9-variable-marker-orders.tsv"

def plan (v : ℕ) (up : Bool) : List Run := get bank 1 v up

def orders : Orders := ordersFromRuns plan

def mask (K v : ℕ) (up : Bool) (wanted : Option ℕ) : ℕ :=
  orderMask K up wanted (plan v up)

private theorem legal : ∀ t : Fin last, ∀ b : Bool, legalRuns (t.val+1) b (plan (t.val+1) b) = true := by
  decide +kernel

theorem masksCorrect {K v j : ℕ} (lo : 1 ≤ v) (hi : v ≤ last) (inside : j < K)
    (b : Bool) (wanted : Option ℕ) :
    digit (mask K v b wanted) j = if choose orders v b j = wanted then radix-1 else 0 := by
  have check := legal ⟨v-1, by omega⟩ b
  rw [Nat.sub_add_cancel lo] at check
  exact digit_orderMask (data := plan) check inside wanted

end Marker

namespace Pair

abbrev width : ℕ := 625
abbrev last : ℕ := 280

private def plain : Bank := d9OrderBank% 625, 249, 280, "data/d9-variable-pair-orders-0.tsv"
private def penalized : Bank := d9OrderBank% 625, 249, 280, "data/d9-variable-pair-orders-16.tsv"

def plan (penalty16 : Bool) (v : ℕ) (up : Bool) : List Run :=
  if v ≤ 248 then AdaptivePairOrders.plan penalty16 v up
  else get (if penalty16 then penalized else plain) 249 v up

def orders (penalty16 : Bool) : Orders := ordersFromRuns (plan penalty16)

def mask (penalty16 : Bool) (v : ℕ) (up : Bool) (wanted : Option ℕ) : ℕ :=
  orderMask width up wanted (plan penalty16 v up)

private theorem tail_legal : ∀ penalty16 : Bool, ∀ t : Fin 32, ∀ b : Bool,
    legalRuns (249+t.val) b (plan penalty16 (249+t.val) b) = true := by
  decide +kernel

theorem masksCorrect (penalty16 : Bool) {v j : ℕ} (lo : 1 ≤ v) (hi : v ≤ last) (inside : j < width)
    (b : Bool) (wanted : Option ℕ) :
    digit (mask penalty16 v b wanted) j = if choose (orders penalty16) v b j = wanted then radix-1 else 0 := by
  apply digit_orderMask (data := plan penalty16) _ inside wanted
  change v ≤ 280 at hi
  by_cases early : v ≤ 248
  · simpa only [plan, ite_eq_left early] using AdaptivePairOrders.plan_legal penalty16 lo early b
  · have check := tail_legal penalty16 ⟨v-249, by omega⟩ b
    rwa [show 249+(v-249)=v by omega] at check

theorem old_mask (penalty16 : Bool) {v : ℕ} (hi : v ≤ 248) :
    mask penalty16 v = AdaptivePairOrders.mask penalty16 v := by
  funext b wanted
  simp only [mask, plan, ite_eq_left hi, AdaptivePairOrders.mask]

end Pair

end OppermannP2.AdaptiveD9VariableOrders
