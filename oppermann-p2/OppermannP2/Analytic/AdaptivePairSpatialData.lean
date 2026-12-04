import OppermannP2.Analytic.AdaptivePairSpatialWord
import OppermannP2.Analytic.AdaptivePairCandidates

/-! Archived support words for the fifteen final modulus bins of each
of the 614 selected pair rectangles. -/

namespace OppermannP2.AdaptivePairSpatialData

open AdaptivePairCandidates (entry)
open private lines parseNat from OppermannP2.Analytic.AdaptiveTrace

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

open Lean Elab Term in
elab "adaptivePairSupportData% " path:str : term => do
  let raw ← lines path.getString
  let nat := Lean.mkConst ``Nat
  let entryType := mkApp2 (Lean.mkConst ``Prod [.zero,.zero]) nat nat
  let rowType := mkApp (Lean.mkConst ``Array [.zero]) entryType
  let mut rows := #[]
  for items in raw do
    let _p :: _q :: row := items | throwError "invalid pair support row"
    if row.length != 15 then throwError "pair support must have fifteen bins"
    let entries ← row.mapM fun cell => do
      let [kind, word] := cell.splitOn "," | throwError "invalid pair support cell"
      let kind ← parseNat kind
      if 3 < kind then throwError "invalid type for pair support cell"
      let word ← parseNat word
      pure (mkApp4 (Lean.mkConst ``Prod.mk [.zero,.zero]) nat nat (mkRawNatLit kind) (mkRawNatLit word))
    rows := rows.push (← Meta.mkArrayLit entryType entries)
  if rows.size != 614 then throwError "expected 614 support rows"
  Meta.mkArrayLit rowType rows.toList

def rows : Array (Array (ℕ×ℕ)) := adaptivePairSupportData% "data/first-d9-analytic-support.tsv"

def atBin (i k : ℕ) : ℕ×ℕ := (((rows[i]?).getD #[])[k-1]?).getD (3,0)

def spatial (i : ℕ) : Option ℕ :=
  let c := entry i
  AdaptivePairSpatialWord.spatial c.p c.q c.level (fun k => (atBin i k).2)

theorem first_word : spatial 0 = some (entry 0).spatial := by
  decide +kernel

def entry_ok (i : ℕ) : Prop :=
  spatial i = some (entry i).spatial ∧ (entry i).level % 8 = 0 ∧
    4*((entry i).p+1) ≤ (entry i).level

instance (i : ℕ) : Decidable (entry_ok i) := by
  unfold entry_ok
  infer_instance

end OppermannP2.AdaptivePairSpatialData
