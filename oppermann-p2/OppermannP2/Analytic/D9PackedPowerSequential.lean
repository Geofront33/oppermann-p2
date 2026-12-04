import OppermannP2.Analytic.D9PackedPowers

/-! Check a slice against the original power array by a single traversal of its entries. -/

namespace OppermannP2.D9CoarseProfile

open BrunBudget

private def checkConsecutive {α : Type*} (compare : ℕ → α → Bool) : ℕ → ℕ → List α → Bool
  | _, 0, _ => true
  | _, _+1, [] => false
  | first, count+1, entry :: rest =>
    compare first entry && checkConsecutive compare (first+1) count rest

private theorem checkConsecutive_eq {α : Type*} (compare : ℕ → α → Bool)
    (entries : List α) (start count : ℕ) :
    checkConsecutive compare start count (entries.drop start) = (List.range' start count).all fun i =>
      match entries[i]? with
      | none => false
      | some entry => compare i entry := by
  induction count generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ,List.all_cons,←List.head?_drop]
    cases tail : entries.drop start with
    | nil => rfl
    | cons entry later =>
      have rest : entries.drop (start+1)=later := by
        rw [←List.drop_drop (i:=1) (j:=start),tail]
        rfl
      simp only [checkConsecutive,List.head?_cons]
      rw [←rest,ih]

def PackedPowers.checkSliceSequential (bank : PackedPowers) (entries : Array PowerEntry)
    (start count : ℕ) : Bool :=
  checkConsecutive (fun i entry =>
    let actual := bank.read i
    decide (actual.exponent=entry.exponent) && decide (actual.upper=entry.upper))
    start count (entries.toList.drop start)

theorem PackedPowers.checkSliceSequential_eq (bank : PackedPowers) (entries : Array PowerEntry)
    (start count : ℕ) : bank.checkSliceSequential entries start count=bank.checkSlice entries start count := by
  unfold checkSliceSequential
  rw [checkConsecutive_eq]
  simp only [checkSlice,Array.getElem?_toList]
  apply congrArg (fun accept => (List.range' start count).all accept)
  funext i
  cases entries[i]? <;> rfl

open Lean Meta Elab Term in
private def proveSlice (expected : Option Expr) : TermElabM Expr := do
  let some type := expected | throwError "missing power slice equality"
  let type ← instantiateMVars type
  let name ← mkFreshUserName `packedPowerSlice
  addDecl (.thmDecl {name,levelParams:=[],type,value:=←mkEqRefl (mkConst ``Bool.true)})
  return mkConst name

elab "checkedPowerSlice%" : term <= expected => proveSlice expected

#print axioms PackedPowers.checkSliceSequential_eq

end OppermannP2.D9CoarseProfile
