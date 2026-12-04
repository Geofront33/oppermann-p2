import OppermannP2.Analytic.WeightedFirstMarkedChecks
import OppermannP2.Analytic.AdaptivePackedDeficitSlack3

/-! A second full-deficit support profile on a narrow prefix, used at
slack three only where it lowers the selected first-row debit. -/
namespace OppermannP2.WeightedFirstMarkedSlack3Exact

open Finset Lean Elab Term LegendreP2
open HalfTable.Packed (read)
open WeightedFirstMarkedData (Cell column)
open private lines parseNat from OppermannP2.Analytic.AdaptiveTrace
open private WeightedFirstMarkedData.readCell from OppermannP2.Analytic.WeightedFirstMarkedData

structure Replacement where
  bit : ℕ
  cell : Cell
  spatial : ℕ
  baseline : ℕ

elab "weightedSlack3Data% " path:str : term => do
  let rows ← lines path.getString
  let ty := Lean.mkConst ``Replacement
  let numeral := mkRawNatLit
  let none := mkApp (Lean.mkConst ``Option.none [.zero]) ty
  let mut patches := Array.replicate 192 none
  let mut previous := 46
  for row in rows do
    let [i,r,rho,kind,lag,d0,d1,d2,len,neg,price,spatial,baseline] := row |
      throwError "invalid slack-three replacement"
    let i ← parseNat i
    if i ≤ previous || i > 238 then throwError "unordered slack-three replacements"
    previous := i
    let m ← WeightedFirstMarkedData.readCell (← parseNat kind) (← parseNat lag)
      (← parseNat d0) (← parseNat d1) (← parseNat d2) (← parseNat len) (← parseNat neg)
    let c := mkApp3 (Lean.mkConst ``Cell.mk) (numeral (← parseNat rho)) m (numeral (← parseNat price))
    let p := mkApp4 (Lean.mkConst ``Replacement.mk) (numeral (← parseNat r)) c
      (numeral (← parseNat spatial)) (numeral (← parseNat baseline))
    patches := patches.set! (i-47) (mkApp2 (Lean.mkConst ``Option.some [.zero]) ty p)
  Meta.mkArrayLit (mkApp (Lean.mkConst ``Option [.zero]) ty) patches.toList

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 400000
set_option exponentiation.threshold 10000000

noncomputable section

private noncomputable def patches : Array (Option Replacement) :=
  weightedSlack3Data% "data/first-d9-slack3.tsv"

noncomputable def patch (i : ℕ) : Option Replacement := patches[i-47]?.getD none

private def replaceCell (before : ℕ → Cell) (r : ℕ) : Option Replacement → Cell
  | none => before r
  | some p => if r = p.bit then p.cell else before r

noncomputable def cell (i r : ℕ) : Cell := replaceCell (WeightedFirstMarkedData.cell i) r (patch i)

private def replaceSpatial (before : ℕ) : Option Replacement → ℕ
  | none => before
  | some p => p.spatial

noncomputable def spatial (i : ℕ) : ℕ := replaceSpatial (WeightedFirstMarkedData.spatial i) (patch i)

theorem cell_here {i : ℕ} {p : Replacement} (h : patch i = some p) : cell i p.bit = p.cell :=
  (congrArg (replaceCell (WeightedFirstMarkedData.cell i) p.bit) h).trans (if_pos rfl)

theorem cell_elsewhere {i r : ℕ} {p : Replacement} (h : patch i = some p) (ne : r ≠ p.bit) :
    cell i r = WeightedFirstMarkedData.cell i r :=
  (congrArg (replaceCell (WeightedFirstMarkedData.cell i) r) h).trans (if_neg ne)

theorem spatial_none {i : ℕ} (h : patch i = none) : spatial i = WeightedFirstMarkedData.spatial i :=
  congrArg (replaceSpatial (WeightedFirstMarkedData.spatial i)) h

theorem spatial_some {i : ℕ} {p : Replacement} (h : patch i = some p) : spatial i = p.spatial :=
  congrArg (replaceSpatial (WeightedFirstMarkedData.spatial i)) h

noncomputable def computed (i : ℕ) : ℕ :=
  AdaptiveMarkedSpatial.spatialWord (WeightedMarkedBin.capWord i) (column i).modulusEnd
    (fun r => (cell i r).method.word i r (cell i r).density)

noncomputable def normalized (c : Cell) : ℕ :=
  BrunBudget.productWord AdaptiveMarkedSpatial.normWord c.proposed

noncomputable def rawBaseline (i : ℕ) : ℕ :=
  ∑ r ∈ range (column i).modulusEnd, normalized (WeightedFirstMarkedData.cell i r)

noncomputable def updatedWord (i : ℕ) (p : Replacement) : ℕ :=
  BrunBudget.productWord (WeightedMarkedBin.capWord i)
    (p.baseline - normalized (WeightedFirstMarkedData.cell i p.bit) +
      normalized p.cell)

noncomputable def checkedPatch (i : ℕ) (p : Replacement) : Prop :=
  p.bit+3 = (column i).modulusEnd ∧ (column i).level < 509 ∧
  p.cell.density = min (WeightedFirstMarkedData.cell i p.bit).density
    (read AdaptivePackedDeficitSlack3.row190 true (column i).level <<< 12) ∧
  p.cell.method.Valid i p.bit ∧ p.cell.method.word i p.bit p.cell.density = p.cell.proposed ∧
  rawBaseline i = p.baseline ∧ updatedWord i p = p.spatial

noncomputable instance (i : ℕ) (p : Replacement) : Decidable (checkedPatch i p) := by unfold checkedPatch; infer_instance

noncomputable def Checked (i : ℕ) : Prop := (patch i).all (fun p => decide (checkedPatch i p)) = true

noncomputable instance (i : ℕ) : Decidable (Checked i) := inferInstanceAs (Decidable ((patch i).all (fun p => decide (checkedPatch i p)) = true))

set_option maxHeartbeats 1000000

private theorem checkedPart0 : ∀ i : Fin 24, Checked (47+i.val) := by decide +kernel
private theorem checkedPart1 : ∀ i : Fin 24, Checked (71+i.val) := by decide +kernel
private theorem checkedPart2 : ∀ i : Fin 24, Checked (95+i.val) := by decide +kernel
private theorem checkedPart3 : ∀ i : Fin 24, Checked (119+i.val) := by decide +kernel
private theorem checkedPart4 : ∀ i : Fin 24, Checked (143+i.val) := by decide +kernel
private theorem checkedPart5 : ∀ i : Fin 24, Checked (167+i.val) := by decide +kernel
private theorem checkedPart6 : ∀ i : Fin 24, Checked (191+i.val) := by decide +kernel
private theorem checkedPart7 : ∀ i : Fin 24, Checked (215+i.val) := by decide +kernel

private theorem checkedChunks (c : Fin 8) : ∀ i : Fin 24, Checked (47+24*c.val+i.val) := by
  fin_cases c
  · exact checkedPart0
  · exact checkedPart1
  · exact checkedPart2
  · exact checkedPart3
  · exact checkedPart4
  · exact checkedPart5
  · exact checkedPart6
  · exact checkedPart7

theorem total_eq : AdaptivePackedMarkedLedger.total spatial = 8683453614935 := by decide +kernel

theorem checked_at {i : ℕ} (hi : i ∈ Icc 47 238) : Checked i := by
  obtain ⟨lower, upper⟩ := mem_Icc.mp hi
  let c : Fin 8 := ⟨(i-47)/24,by omega⟩
  let r : Fin 24 := ⟨(i-47)%24,by omega⟩
  have eq : 47+24*c.val+r.val=i := by dsimp [c,r]; omega
  simpa only [eq] using checkedChunks c r

theorem checked_some {i : ℕ} {p : Replacement} (hi : i ∈ Icc 47 238)
    (h : patch i = some p) : checkedPatch i p :=
  of_decide_eq_true ((congrArg (Option.all (fun q => decide (checkedPatch i q))) h).symm.trans
    (checked_at hi))

end
end OppermannP2.WeightedFirstMarkedSlack3Exact
