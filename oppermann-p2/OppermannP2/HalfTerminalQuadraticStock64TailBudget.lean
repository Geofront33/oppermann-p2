import OppermannP2.HalfTerminalQuadraticExtendedAffineBudget
import OppermannP2.HalfTerminalQuadraticStock64Room
import OppermannP2.HalfTerminalQuadraticStock64TailMoments

/-! The two shared moment banks check the complete stock64 tail budget. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open Finset HalfJoint Lean Elab Term
open LegendreP2.Elementary (up)
open private cachedBase cachedBase_eq from OppermannP2.HalfTerminalQuadraticRebate800WideGeometry

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def tailStart : ℕ := 8705

private structure BudgetReceipt where
  leftIndex : ℕ
  rightIndex : ℕ
  tailCost : ℕ
  headCost : ℕ

elab "stock64BudgetReceipts%" : term => do
  let some source := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing stock64 source directory"
  let archive := source / ".." /
    "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/affine-path-scout/stock64"
  let data ← IO.FS.lines (archive / "tail-budgets.tsv")
  unless data.size = 99 do throwError "incorrect stock64 budget count"
  let mut entries := #[]
  for line in data do
    let some [first, last, tailCost, headCost, _reserve] := (line.splitOn "\t").mapM String.toNat?
      | throwError "invalid stock64 budget record {line}"
    entries := entries.push (mkApp4 (mkConst ``BudgetReceipt.mk) (mkRawNatLit first) (mkRawNatLit last)
      (mkRawNatLit tailCost) (mkRawNatLit headCost))
  return ← Meta.mkListLit (mkConst ``BudgetReceipt) entries.toList

private def budgets : List BudgetReceipt := stock64BudgetReceipts%
private def budgetAt (i : ℕ) : BudgetReceipt := budgets.getD i ⟨0,0,0,0⟩

def tailCap (i : Fin 99) : ℕ := (budgetAt i.val).tailCost
def headAllowance (i : Fin 99) : ℕ := (budgetAt i.val).headCost

private def bankFor (i : Fin 99) : Fin 2 := if (rowAt i).lo < 30398 then 0 else 1
private def left (i : Fin 99) : ℕ := feeAddress (rowAt i).lo tailStart 0-10950
private def count (i : Fin 99) : ℕ := (rowAt i).hi-400-tailStart
private def span (i : Fin 99) : ℕ := (rowAt i).hi-(rowAt i).lo
private def shifted (i : Fin 99) : ℕ := (rowAt i).lo-momentAnchor (bankFor i)
private def height (i : Fin 99) : ℕ := (rowAt i).hi-400

/-- The tail fee is clipped to zero at the end of its row. -/
def tailFee (i : Fin 99) (k : ℕ) : ℕ :=
  if k<height i then (tailLine (feeAddress (rowAt i).lo k 0)).fee (rowAt i).lo (rowAt i).hi k else 0

theorem tailFee_live (i : Fin 99) {k : ℕ} (before : k<(rowAt i).hi-400) :
    tailFee i k = (tailLine (feeAddress (rowAt i).lo k 0)).fee (rowAt i).lo (rowAt i).hi k :=
  ite_eq_left before

private def cap_a (i : Fin 99) : SharedMoments :=
  interceptMoments (bankFor i) (budgetAt i.val).leftIndex (budgetAt i.val).rightIndex

private def cap_h (i : Fin 99) : SharedMoments :=
  slopeMoments (bankFor i) (budgetAt i.val).leftIndex (budgetAt i.val).rightIndex

private def BudgetChecked (i : Fin 99) : Prop :=
  let data := budgetAt i.val
  let bank := bankFor i
  let r := rowAt i
  data.leftIndex < (momentPoints bank).length ∧ data.rightIndex < (momentPoints bank).length ∧
    (momentPoint bank data.leftIndex).position=left i ∧
    (momentPoint bank data.rightIndex).position=left i+count i ∧
    10950 ≤ feeAddress r.lo tailStart 0 ∧
    momentBase bank+left i+shifted i=tailStart ∧
    affinePanelCap (tailIntercept (left i)+span i*tailSlope (left i))
      (momentBase bank+left i) (count i) (shifted i) (height i) 21100500 (span i)
      (cap_a i) (cap_h i) ≤ tailCap i ∧
    headAllowance i+tailCap i+squareWord r.hi+2214299 ≤
      grossWord (cachedBase r.lo) r.hi (height i)

private noncomputable instance (i : Fin 99) : Decidable (BudgetChecked i) := by
  unfold BudgetChecked
  infer_instance

private theorem checked : ∀ i : Fin 99, BudgetChecked i := by
  decide +kernel

theorem budget_reserve (i : Fin 99) :
    headAllowance i+tailCap i+squareWord (rowAt i).hi+2214299 ≤
      grossWord (baseWord (rowAt i).lo) (rowAt i).hi ((rowAt i).hi-400) := by
  simpa only [height, cachedBase_eq] using (checked i).2.2.2.2.2.2.2

theorem budget_room (i : Fin 99) :
    headAllowance i+tailCap i+squareWord (rowAt i).hi <
      grossWord (baseWord (rowAt i).lo) (rowAt i).hi ((rowAt i).hi-400) :=
  (Nat.lt_add_of_pos_right (by decide : 0<2214299)).trans_le (budget_reserve i)

theorem minimum_budget_attained :
    headAllowance 82+tailCap 82+squareWord (rowAt 82).hi+2214299 =
      grossWord (baseWord (rowAt 82).lo) (rowAt 82).hi ((rowAt 82).hi-400) := by
  rw [←cachedBase_eq]
  decide +kernel

theorem tail_budget (i : Fin 99) :
    (∑ j ∈ range ((rowAt i).hi-400-tailStart),
      centeredFeeSharperLower (tailStart+j) (tailFee i (tailStart+j)) (tailFee i (tailStart+j+1))) ≤
      tailCap i := by
  obtain ⟨firstFits, lastFits, first, last, address, translated, caps, _⟩ := checked i
  have hi := (rowAt_bounds i).2.1
  have lo := (rowAt_bounds i).1
  have hiBound := (rowAt_bounds i).2.2.1
  have countPos : 0 < count i := by dsimp [count, tailStart]; omega
  have trim : 0 < height i := by dsimp [height]; omega
  have basePos : 0 < momentBase (bankFor i)+left i := by
    have pos : ∀ b : Fin 2, 0 < momentBase b := by decide +kernel
    exact (pos _).trans_le (Nat.le_add_right _ _)
  have start : 3334 ≤ momentBase (bankFor i)+left i+shifted i := by rw [translated]; decide
  have moments := moment_pair (bankFor i) firstFits lastFits first last (Nat.le_add_right (left i) (count i))
  simp only [Nat.add_sub_cancel_left] at moments
  have bound := affine_tail_le (base:=momentBase (bankFor i)+left i) (count:=count i)
    (shift:=shifted i) (height:=height i) (ticks:=21100500) (span:=span i) (limit:=tailCap i)
    (fun j => tailIntercept (left i+j)) (fun j => tailSlope (left i+j))
    countPos basePos start trim (fun j listed => by
      have inside := mem_range.mp listed
      rw [translated]
      apply compressed_tail_ticks_through30896
      · dsimp [tailStart]; omega
      · dsimp [count, tailStart] at inside ⊢; omega)
    moments.1 moments.2 caps
  rw [translated] at bound
  have fee (j : ℕ) : tailFee i (tailStart+j) =
      up (affineRaw (count i) (span i) (fun a => tailIntercept (left i+a))
        (fun a => tailSlope (left i+a)) j) (height i) := by
    have index : feeAddress (rowAt i).lo (tailStart+j) 0-10950=left i+j := by
      dsimp [left, feeAddress] at address ⊢
      omega
    have live : tailStart+j<height i ↔ j<count i := by dsimp [count, height, tailStart]; omega
    unfold tailFee affineRaw
    by_cases before : j<count i
    · rw [ite_eq_left (live.mpr before), ite_eq_left before, tailLine_fee, index]
      rfl
    · rw [ite_eq_right (fun h => before (live.mp h)), ite_eq_right before]
      unfold up
      rw [Nat.zero_add, Nat.div_eq_of_lt (by omega : height i-1<height i)]
  convert bound using 1
  apply sum_congr rfl
  intro j _
  rw [fee j, show tailStart+j+1=tailStart+(j+1) by omega, fee (j+1)]

/-- The score 8704 term includes the next fee at the seam, score 8705. -/
def headCharge (fee : ℕ → ℕ) : ℕ :=
  lowWord fee+middleWord fee+
    ∑ j ∈ range (tailStart-3200), centeredFeeSharperLower (3200+j) (fee (3200+j)) (fee (3200+j+1))

theorem markingWord_of_head_and_tail_bound (i : Fin 99) {fee : ℕ → ℕ} {headCap tailLimit : ℕ}
    (head : headCharge fee ≤ headCap)
    (same : ∀ k, tailStart ≤ k → k<(rowAt i).hi-400 → fee k=tailFee i k)
    (tailBound : (∑ j∈range ((rowAt i).hi-400-tailStart),
      centeredFeeSharperLower (tailStart+j) (tailFee i (tailStart+j)) (tailFee i (tailStart+j+1))) ≤ tailLimit) :
    sharpenedMarkingWord ((rowAt i).hi-400) fee ≤ headCap+tailLimit := by
  let Y := height i
  let boundary := tailStart-3200
  let clipped := fun j : ℕ => if j<Y-3200 then fee (3200+j) else 0
  have large : tailStart < Y := by
    have bounds := rowAt_bounds i
    dsimp [Y, height, tailStart]
    omega
  have first (j : ℕ) : 3200+(boundary+j)=tailStart+j := by dsimp [boundary, tailStart]; omega
  have overlap (j : ℕ) : clipped (boundary+j)=tailFee i (tailStart+j) := by
    by_cases live : tailStart+j<Y
    · have inside : boundary+j<Y-3200 := by dsimp [boundary, tailStart] at *; omega
      rw [show clipped (boundary+j)=fee (3200+(boundary+j)) from ite_eq_left inside, first]
      exact same _ (Nat.le_add_right _ _) live
    · have outside : ¬ boundary+j<Y-3200 := by dsimp [boundary, tailStart] at *; omega
      exact (ite_eq_right outside).trans (ite_eq_right live).symm
  have headSum : (∑ j ∈ range boundary, centeredFeeSharperLower
      (3200+j) (clipped j) (clipped (j+1))) =
      ∑ j ∈ range boundary, centeredFeeSharperLower (3200+j) (fee (3200+j)) (fee (3200+j+1)) := by
    apply sum_congr rfl
    intro j listed
    have inside := mem_range.mp listed
    have live : j<Y-3200 := by dsimp [boundary, tailStart] at *; omega
    have next : j+1<Y-3200 := by dsimp [boundary, tailStart] at *; omega
    simp only [clipped, ite_eq_left live, ite_eq_left next, Nat.add_assoc]
  have tailSum : (∑ j ∈ range (Y-tailStart), centeredFeeSharperLower
      (3200+(boundary+j)) (clipped (boundary+j)) (clipped (boundary+j+1))) =
      ∑ j ∈ range (Y-tailStart), centeredFeeSharperLower (tailStart+j)
        (tailFee i (tailStart+j)) (tailFee i (tailStart+j+1)) := by
    apply sum_congr rfl
    intro j _
    rw [first, overlap, show boundary+j+1=boundary+(j+1) by omega, overlap, Nat.add_assoc]
  have lengths : Y-3200=boundary+(Y-tailStart) := by dsimp [boundary, tailStart] at *; omega
  change lowWord fee+middleWord fee+
    (∑ j ∈ range (Y-3200), centeredFeeSharperLower (3200+j) (clipped j) (clipped (j+1))) ≤ _
  rw [lengths, sum_range_add, headSum, tailSum, ←Nat.add_assoc]
  exact Nat.add_le_add head tailBound

theorem markingWord_of_head_bound (i : Fin 99) {fee : ℕ → ℕ} {headCap : ℕ}
    (head : headCharge fee ≤ headCap)
    (same : ∀ k, tailStart ≤ k → k<(rowAt i).hi-400 → fee k=tailFee i k) :
    sharpenedMarkingWord ((rowAt i).hi-400) fee ≤ headCap+tailCap i :=
  markingWord_of_head_and_tail_bound i head same (tail_budget i)

theorem markingWord_of_head (i : Fin 99) {fee : ℕ → ℕ}
    (head : headCharge fee ≤ headAllowance i)
    (same : ∀ k, tailStart ≤ k → k<(rowAt i).hi-400 → fee k=tailFee i k) :
    sharpenedMarkingWord ((rowAt i).hi-400) fee ≤ headAllowance i+tailCap i :=
  markingWord_of_head_bound i head same

#print axioms tail_budget
#print axioms budget_room
#print axioms minimum_budget_attained
#print axioms markingWord_of_head

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
