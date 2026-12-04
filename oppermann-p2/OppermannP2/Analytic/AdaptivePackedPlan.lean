import OppermannP2.Analytic.AdaptivePackedMasks
import OppermannP2.Analytic.AdaptiveTrace

namespace OppermannP2.AdaptivePackedPlan

open AdaptivePackedMasks AdaptiveReplay LegendreP2.FiniteSieve.SimdWords
open private lines parseNat from OppermannP2.Analytic.AdaptiveTrace

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

private abbrev levels : ℕ := 829

/-- Group consecutive equal five-bit tags without decoding to a width-sized Lean array. -/
private def compress (word : ℕ) : List Run := Id.run do
  let mut bits := word
  let mut last := bits % 32
  let mut length := 0
  let mut result : Array Run := #[]
  for _ in [:levels] do
    let tag := bits % 32
    if tag != last then
      result := result.push ⟨length, if last = 0 then none else some (last - 1)⟩
      last := tag
      length := 0
    length := length + 1
    bits := bits >>> 5
  result := result.push ⟨length, if last = 0 then none else some (last - 1)⟩
  return result.toList

open Lean Elab Term in
private def runTerm (r : Run) : Expr :=
  mkApp2 (Lean.mkConst ``Run.mk) (toExpr r.length) (toExpr r.proposal)

open Lean Elab Term in
elab "adaptivePackedPlan% " path:str : term => do
  let raw ← lines path.getString
  let runType := Lean.mkConst ``Run
  let listType := mkApp (Lean.mkConst ``List [Level.zero]) runType
  let entryType := mkApp2 (Lean.mkConst ``Prod [Level.zero, Level.zero]) listType listType
  let entry lo hi := mkApp4 (Lean.mkConst ``Prod.mk [Level.zero, Level.zero]) listType listType lo hi
  let empty ← Meta.mkListLit runType []
  let mut result := #[entry empty empty]
  for row in raw do
    match row with
    | ["orders", v, lo, hi] =>
      let score ← parseNat v
      let lower ← parseNat lo
      let upper ← parseNat hi
      if score != result.size || lower >>> (5 * levels) != 0 || upper >>> (5 * levels) != 0 then
        throwError "invalid score or oversized adaptive order word"
      let lower ← Meta.mkListLit runType ((compress lower).map runTerm)
      let upper ← Meta.mkListLit runType ((compress upper).map runTerm)
      result := result.push (entry lower upper)
    | _ => pure ()
  if result.size ≠ 191 then throwError "adaptive plan must contain scores 1 through 190"
  return ← Meta.mkArrayLit entryType result.toList

private def planData : Array (List Run × List Run) :=
  adaptivePackedPlan% "data/first-adaptive-dense.tsv"

/-- The two order run lists at the given score. -/
def plan (v : ℕ) (up : Bool) : List Run :=
  let lanes := planData[v]?.getD ([], [])
  if up then lanes.2 else lanes.1

def orders : Orders := ordersFromRuns plan

private def legalRange (first length : ℕ) : Bool :=
  (List.range length).all fun i =>
    let score := first + i
    legalRuns score false (plan score false) && legalRuns score true (plan score true)

private theorem legal_at {first length v : ℕ} (ok : legalRange first length)
    (lo : first ≤ v) (hi : v < first + length) (up : Bool) :
    legalRuns v up (plan v up) = true := by
  have member : v - first ∈ List.range length := List.mem_range.mpr (by omega)
  have both := List.all_eq_true.mp ok (v - first) member
  simp only [Bool.and_eq_true, Nat.add_sub_of_le lo] at both
  cases up <;> first | exact both.1 | exact both.2

private theorem checked001 : legalRange 1 32 := by decide +kernel
private theorem checked033 : legalRange 33 32 := by decide +kernel
private theorem checked065 : legalRange 65 32 := by decide +kernel
private theorem checked097 : legalRange 97 32 := by decide +kernel
private theorem checked129 : legalRange 129 32 := by decide +kernel
private theorem checked161 : legalRange 161 30 := by decide +kernel

/-- Every archived choice in both directions is legal at its run's left endpoint. -/
theorem plan_legal {v : ℕ} (lo : 1 ≤ v) (hi : v ≤ 190) (up : Bool) :
    legalRuns v up (plan v up) = true := by
  by_cases h : v < 33
  · exact legal_at checked001 lo h up
  by_cases h' : v < 65
  · exact legal_at checked033 (by omega) h' up
  by_cases h' : v < 97
  · exact legal_at checked065 (by omega) h' up
  by_cases h' : v < 129
  · exact legal_at checked097 (by omega) h' up
  by_cases h' : v < 161
  · exact legal_at checked129 (by omega) h' up
  · exact legal_at checked161 (by omega) (by omega) up

def mask (columns v : ℕ) (up : Bool) (wanted : Option ℕ) : ℕ :=
  orderMask columns up wanted (plan v up)

/-- The archived mask selects exactly those lanes choosing its order. -/
theorem masksCorrect {columns v j : ℕ} (lo : 1 ≤ v) (hi : v ≤ 190) (inside : j < columns)
    (up : Bool) (wanted : Option ℕ) :
    digit (mask columns v up wanted) j =
      if choose orders v up j = wanted then radix - 1 else 0 :=
  digit_orderMask (data := plan) (plan_legal lo hi up) inside wanted

#print axioms plan_legal
#print axioms masksCorrect

end OppermannP2.AdaptivePackedPlan
