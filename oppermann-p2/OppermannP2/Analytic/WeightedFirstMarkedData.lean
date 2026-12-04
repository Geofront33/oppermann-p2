import OppermannP2.Analytic.WeightedMarkedCell
import OppermannP2.Analytic.AdaptivePackedMarkedLedger

/-! Directed rectangle candidates for the first D9 row. Each candidate's
inequalities and its complete spatial sum are checked by the kernel. -/

namespace OppermannP2.WeightedFirstMarkedData

open Finset Lean Elab Term
open WeightedMarkedCell (Method)
open AdaptivePackedMarkedHarmonics (archive)
open private lines parseNat from OppermannP2.Analytic.AdaptiveTrace

structure Cell where
  density : ℕ
  method : Method
  proposed : ℕ

structure Column where
  level : ℕ
  modulusEnd : ℕ
  early : ℕ
  proposed : ℕ
  cells : Array Cell

private def readCell (kind lag d0 d1 d2 len neg : ℕ) : TermElabM Expr := do
  let numeral := mkRawNatLit
  let powers := mkApp4 (Lean.mkConst ``BrunBudget.Powers.mk) (numeral d0) (numeral d1)
    (numeral d2) (numeral len)
  match kind with
  | 0 => return mkApp2 (Lean.mkConst ``Method.direct) (numeral d0) (numeral d1)
  | 1 => return mkApp (Lean.mkConst ``Method.completeModulus) powers
  | 2 => return mkApp (Lean.mkConst ``Method.completePrime) powers
  | 3 => return mkApp2 (Lean.mkConst ``Method.truncateModulus) (numeral lag) powers
  | 4 => return mkApp3 (Lean.mkConst ``Method.truncatePrime) (numeral lag) (numeral neg) powers
  | _ => throwError "invalid weighted rectangle method"

elab "weightedMarkedData% " path:str : term => do
  let entries ← lines path.getString
  let numeral := mkRawNatLit
  let mut columns := #[]
  let mut cells := #[]
  let mut rs : Array Nat := #[]
  for row in entries do
    match row with
    | ["cell", i, r, rho, method, lag, d0, d1, d2, len, neg, word] =>
      let i ← parseNat i
      let r ← parseNat r
      let rho ← parseNat rho
      let word ← parseNat word
      if i != 47 + columns.size then throwError "unordered weighted cell"
      let m ← readCell (← parseNat method) (← parseNat lag) (← parseNat d0)
        (← parseNat d1) (← parseNat d2) (← parseNat len) (← parseNat neg)
      cells := cells.push (mkApp3 (Lean.mkConst ``Cell.mk) (numeral rho) m (numeral word))
      rs := rs.push r
    | ["column", i, level, last, early, _, word] =>
      let i ← parseNat i
      let level ← parseNat level
      let last ← parseNat last
      let early ← parseNat early
      let word ← parseNat word
      if i != 47 + columns.size || cells.size != last - early ||
         !(rs.toList.zipIdx.all (fun (r,j) => r == early+j)) then
        throwError "incomplete weighted column {i}"
      let inside ← Meta.mkArrayLit (Lean.mkConst ``Cell) cells.toList
      columns := columns.push (mkApp5 (Lean.mkConst ``Column.mk) (numeral level) (numeral last)
        (numeral early) (numeral word) inside)
      cells := #[]
      rs := #[]
    | _ => throwError "malformed weighted rectangle row"
  if columns.size != 192 || !cells.isEmpty then throwError "expected 192 complete weighted columns"
  return ← Meta.mkArrayLit (Lean.mkConst ``Column) columns.toList

set_option maxRecDepth 60000
set_option maxHeartbeats 0

noncomputable section

private def columns : Array Column := weightedMarkedData% "data/first-d9-weighted-cells.tsv"

def column (i : ℕ) : Column := columns[i-47]?.getD ⟨0,0,0,0,#[]⟩

def cell (i r : ℕ) : Cell :=
  let c := column i
  if r < c.early then ⟨BrunBudget.unit, .early, 1⟩
  else c.cells[r-c.early]?.getD ⟨BrunBudget.unit, .early, 1⟩

def spatial (i : ℕ) : ℕ := (column i).proposed

def computed (i : ℕ) : ℕ :=
  AdaptiveMarkedSpatial.spatialWord (WeightedMarkedBin.capWord i) (column i).modulusEnd
    (fun r => (cell i r).method.word i r (cell i r).density)

def Checked (i : ℕ) : Prop :=
  (column i).level = (archive i).level ∧
  ((column i).level+3)/4 = (column i).modulusEnd ∧
  2 ≤ (column i).modulusEnd ∧
  (column i).early ≤ (column i).modulusEnd ∧
  computed i = spatial i ∧
  ∀ r : Fin (column i).modulusEnd,
    (cell i r).method.Valid i r ∧ (cell i r).method.word i r (cell i r).density = (cell i r).proposed

instance (i : ℕ) : Decidable (Checked i) := by unfold Checked; infer_instance

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem sample133 : Checked 133 := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem total_eq : AdaptivePackedMarkedLedger.total spatial = 8684175671288 := by decide +kernel

end
end OppermannP2.WeightedFirstMarkedData
