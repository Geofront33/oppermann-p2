import OppermannP2.Analytic.D9TerminalSpatial1837

/-! Numeric inputs for the selected marked rectangles. -/

namespace OppermannP2.D9TerminalFirst

open Finset BrunBudget

set_option Elab.async false
set_option maxRecDepth 12000

open Lean Elab Term in
elab "terminal1837SpatialData%" : term => do
  let raw ← IO.FS.readFile "data/terminal-1837.spatial.tsv"
  let lines := (raw.splitOn "\n").filter (· != "")
  unless lines.length = 701 do throwError "expected 701 terminal rectangle rows"
  let rows ← lines.mapM fun line => do
    let words ← (line.splitOn "\t").mapM fun field =>
      match field.toNat? with
      | some n => pure n
      | none => throwError m!"invalid rectangle word {field}"
    unless words.length = 7 ∧ words[0]! < 4 do throwError "invalid terminal rectangle row"
    pure words.toArray
  return toExpr rows.toArray

private def spatialData : Array (Array ℕ) := terminal1837SpatialData%

def spatialRows (i : ℕ) : RectangleChoice :=
  let row := spatialData[i-185]?.getD #[]
  let atWord (j : ℕ) := row[j]?.getD 0
  ⟨decide (atWord 0%2=1),decide (2 ≤ atWord 0),atWord 1,⟨atWord 2,atWord 3,atWord 4,atWord 5⟩,atWord 6⟩

def spatialWord (i : ℕ) : ℕ := (spatialRows i).spatialWord i

def checkSpan (start width : ℕ) : Bool :=
  (List.range width).all (fun i => decide ((spatialRows (start+i)).Valid (start+i)))

theorem checkSpan_sound {start width i : ℕ} (h : checkSpan start width = true)
    (lo : start ≤ i) (hi : i < start+width) : (spatialRows i).Valid i := by
  have hmem : i-start ∈ List.range width := List.mem_range.mpr (by omega)
  have ok := List.all_eq_true.mp h (i-start) hmem
  simpa only [Nat.add_sub_of_le lo,decide_eq_true_eq] using ok


end OppermannP2.D9TerminalFirst
