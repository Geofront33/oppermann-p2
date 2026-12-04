import OppermannP2.Analytic.AdaptivePackedPlan

/-! Four appended levels for the second adaptive marked block.
The common prefix is the already checked first-column plan. -/

namespace OppermannP2.AdaptivePackedWidePlan

open AdaptivePackedMasks AdaptiveReplay LegendreP2.FiniteSieve.SimdWords
open private lines parseNat from OppermannP2.Analytic.AdaptiveTrace
open private proposalFrom from OppermannP2.Analytic.AdaptivePackedMasks

private def proposal (word j : ℕ) : Option ℕ :=
  let tag := (word >>> (5*j)) % 32
  if tag = 0 then none else some (tag-1)

open Lean Elab Term in
elab "adaptiveExtraOrders% " path:str : term => do
  let raw ← lines path.getString
  let nat := Lean.mkConst ``Nat
  let ty := mkApp2 (Lean.mkConst ``Prod [.zero,.zero]) nat nat
  let entry := fun lo hi => mkApp4 (Lean.mkConst ``Prod.mk [.zero,.zero]) nat nat
    (mkRawNatLit lo) (mkRawNatLit hi)
  let mut words := #[entry 0 0]
  for row in raw do
    let ["extra", v, lo, hi] := row | throwError "invalid extra adaptive order row"
    let score ← parseNat v
    let lo ← parseNat lo
    let hi ← parseNat hi
    if score != words.size || 2^20 ≤ lo || 2^20 ≤ hi then
      throwError "invalid score or oversized extra adaptive order word"
    words := words.push (entry lo hi)
  if words.size != 191 then throwError "extra adaptive plan must contain scores 1 through 190"
  return ← Meta.mkArrayLit ty words.toList

private def extraData : Array (ℕ × ℕ) := adaptiveExtraOrders% "data/second-adaptive-extra.tsv"

def plan (v : ℕ) (up : Bool) : List Run :=
  let entry := extraData[v]?.getD (0,0)
  let word := if up then entry.2 else entry.1
  AdaptivePackedPlan.plan v up ++ (List.range 4).map (fun j => ⟨1,proposal word j⟩)

def orders : Orders := ordersFromRuns plan

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem all_legal :
    ∀ t : Fin 190, ∀ b : Bool, legalRuns (t.val+1) b (plan (t.val+1) b) = true := by
  decide +kernel

theorem plan_legal {v : ℕ} (lo : 1 ≤ v) (hi : v ≤ 190) (b : Bool) :
    legalRuns v b (plan v b) = true := by
  have ok := all_legal ⟨v-1, by omega⟩ b
  simpa only [Nat.sub_add_cancel lo] using ok

def mask (columns v : ℕ) (up : Bool) (wanted : Option ℕ) : ℕ :=
  orderMask columns up wanted (plan v up)

theorem masksCorrect {columns v j : ℕ} (lo : 1 ≤ v) (hi : v ≤ 190) (inside : j < columns)
    (b : Bool) (wanted : Option ℕ) :
    digit (mask columns v b wanted) j = if choose orders v b j = wanted then radix-1 else 0 :=
  digit_orderMask (data := plan) (plan_legal lo hi b) inside wanted

private theorem proposal_append {head extra : List Run} {first j : ℕ}
    (lower : first ≤ j)
    (inside : j < first + (head.map Run.length).sum) :
    proposalFrom (head ++ extra) first j = proposalFrom head first j := by
  induction head generalizing first with
  | nil => simp only [List.map_nil, List.sum_nil, Nat.add_zero] at inside
           omega
  | cons run rest ih =>
      simp only [List.cons_append, proposalFrom]
      split_ifs with here
      · rfl
      · apply ih (by omega)
        simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using inside

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem archived_lengths :
    ∀ t : Fin 190, ∀ b : Bool, ((AdaptivePackedPlan.plan (t.val+1) b).map Run.length).sum = 829 := by
  decide +kernel

/-- Every proposal in the shared prefix is unchanged by the extension. -/
theorem orders_prefix {v j : ℕ} (lo : 1 ≤ v) (hi : v ≤ 190) (inside : j < 829)
    (b : Bool) : orders v b j = AdaptivePackedPlan.orders v b j := by
  have len := archived_lengths ⟨v-1, by omega⟩ b
  simp only [Nat.sub_add_cancel lo] at len
  unfold orders AdaptivePackedPlan.orders ordersFromRuns plan
  apply proposal_append (Nat.zero_le j)
  simpa only [Nat.zero_add, len] using inside

end OppermannP2.AdaptivePackedWidePlan
