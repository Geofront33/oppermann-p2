import OppermannP2.Analytic.AdaptiveSecondD9MarkedCells

/-! Directed candidate powers and prices for the 171 analytical marks at
quarter height 1957. The kernel verifies the numeric witness and matches
each density to the previously certified upper-support word. -/

namespace OppermannP2.AdaptiveSecondD9MarkedData

open Finset Lean Elab Term
open WeightedFirstMarkedData (Cell Column)
open private lines parseNat from OppermannP2.Analytic.AdaptiveTrace
open private WeightedFirstMarkedData.readCell from OppermannP2.Analytic.WeightedFirstMarkedData

elab "secondWeightedMarkedData% " path:str : term => do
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
      let m ← WeightedFirstMarkedData.readCell (← parseNat method) (← parseNat lag) (← parseNat d0)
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
  if columns.size != 171 || !cells.isEmpty then throwError "expected 171 complete weighted columns"
  return ← Meta.mkArrayLit (Lean.mkConst ``Column) columns.toList

set_option maxRecDepth 60000
set_option maxHeartbeats 0

noncomputable section

private def columns : Array Column := secondWeightedMarkedData% "data/second-d9-weighted-cells.tsv"

def column (i : ℕ) : Column := columns[i-47]?.getD ⟨0,0,0,0,#[]⟩

def cell (i r : ℕ) : Cell :=
  let c := column i
  if r < c.early then ⟨BrunBudget.unit, .early, 1⟩
  else c.cells[r-c.early]?.getD ⟨BrunBudget.unit, .early, 1⟩

def spatial (i : ℕ) : ℕ := (column i).proposed

def computed (i : ℕ) : ℕ :=
  AdaptiveMarkedSpatial.spatialWord (AdaptiveSecondD9MarkedCells.capWord i) (column i).modulusEnd
    (fun r => (cell i r).proposed)

def Checked (i : ℕ) : Prop :=
  (column i).level = (WeightedFirstMarkedData.column i).level ∧
  (column i).modulusEnd = (WeightedFirstMarkedData.column i).modulusEnd ∧
  computed i = spatial i ∧
  ∀ r : Fin (column i).modulusEnd,
    (cell i r).density = (WeightedFirstMarkedSlack3Exact.cell i r).density ∧
    AdaptiveSecondD9MarkedCells.Valid i r (cell i r).method ∧
    (cell i r).method.word i r (cell i r).density = (cell i r).proposed

noncomputable instance (i : ℕ) : Decidable (Checked i) := by unfold Checked; infer_instance

set_option Elab.async false

theorem spatial_total : (∑ i ∈ Ico 47 218, spatial i) = 69154898093 := by decide +kernel

end
end OppermannP2.AdaptiveSecondD9MarkedData
