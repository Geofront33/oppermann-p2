import OppermannP2.HalfTerminalFiveUsedLimits
import OppermannP2.HalfTerminalCenteredReplay
import OppermannP2.HalfTerminalBankReplay

/-! Small numeric blocks for archived five-column fee receipts. -/

namespace OppermannP2.HalfTerminalFive

open Lean Elab Term
open HalfTerminalQuadratic (lowWord middleWord centeredSuffix)

set_option Elab.async false
set_option maxRecDepth 44000

/-- A balanced tree keeps evaluation of each packed fee local to one block. -/
inductive FeeBlocks
  | words (packed : ℕ)
  | split (length : ℕ) (left right : FeeBlocks)

def FeeBlocks.get : FeeBlocks → ℕ → ℕ
  | .words packed, i => (packed >>> (64*i)) % 2^64
  | .split length left right, i =>
    if i < length then left.get i else right.get (i-length)

def FeeBlocks.fee (fees : FeeBlocks) (k : ℕ) : ℕ := fees.get (k-1664)

open private readWords from OppermannP2.HalfTerminalFiveFeeWords

private partial def feeBlocksExpr (raw : ByteArray) (first count : Nat) : Expr :=
  if count ≤ 128 then
    mkApp (mkConst ``FeeBlocks.words) (mkRawNatLit (readWords raw 0 8 first count))
  else
    let left := 128*(count/256)
    let left := max 128 left
    mkApp3 (mkConst ``FeeBlocks.split) (mkNatLit left) (feeBlocksExpr raw first left)
      (feeBlocksExpr raw (first+left) (count-left))

elab "fiveFeeBlocks%" file:str count:num : term => do
  let raw ← IO.FS.readBinFile file.getString
  unless raw.size = 8*count.getNat do throwError "incorrect five-column fee block length"
  return feeBlocksExpr raw 0 count.getNat

open Lean Meta in
private def checkReceiptEquality (expected : Option Expr) (value : Expr) : TermElabM Expr := do
  let some type := expected | throwError "missing five-column subtotal equality"
  let type ← instantiateMVars type
  let name ← mkFreshUserName `fiveReceiptSum
  addDecl (.thmDecl {name,levelParams:=[],type,value:=←mkEqRefl value})
  return mkConst name

elab "fiveReceiptSum%" sum:num : term <= expected =>
  checkReceiptEquality expected (mkNatLit sum.getNat)

elab "fiveReceiptTrue%" : term <= expected =>
  checkReceiptEquality expected (mkConst ``Bool.true)

theorem centeredDebit_of_components {height lower middle upper : ℕ} {fee : ℕ → ℕ}
    (low : lowWord (fun k => if k<1664 then 0 else fee k)=lower)
    (mid : middleWord fee=middle) (high : centeredSuffix (height-3200) fee=upper) :
    centeredDebit height fee=lower+middle+upper := by
  unfold centeredDebit centeredDebitFrom
  rw [low,mid,high]

theorem stageLevel_eq_layout {i : ℕ} (positive : 0 < i) : stageLevel i=Layout.level i := by
  cases i with
  | zero => omega
  | succ j => exact Layout.group_score j

theorem stageLevel_mono : Monotone stageLevel := by
  intro i j order
  by_cases positive : 0 < i
  · rw [stageLevel_eq_layout positive,stageLevel_eq_layout (positive.trans_le order)]
    exact Layout.level_mono order
  · rw [show i=0 by omega]
    exact Nat.zero_le _

theorem observation_geometry {i j k cap : ℕ} (live : i<442) (used : j≤cap)
    (within : cap≤WitnessMap.horizon) (active : 1664≤k) (below : k<rowRight i-416) :
    referenceAddress (rowLeft i) k ≤ HalfTerminalQuadratic.terminalHigh ∧
    2*stageLevel j+(rowRight i-416)≤2*rowRight i := by
  have ⟨start,order,finish,span⟩ := row_shape live
  have level := stageLevel_mono (used.trans within)
  rw [show stageLevel WitnessMap.horizon=7921 by
    rw [stageLevel_eq_layout (by decide)]
    decide] at level
  unfold referenceAddress HalfTerminalQuadratic.terminalHigh
  rcases span with narrow|wide <;> omega

theorem rowClaim_of_receipt {i k cap : ℕ} {fee stage : ℕ → ℕ} {limits : ℕ → Limits}
    (live : i<442) (within : cap≤WitnessMap.horizon)
    (active : 1664≤k) (below : k<rowRight i-416) (used : stage k≤cap)
    (eligible : k<stageLevel cap → stageLevel (stage k)≤k)
    (receipt : (limits (stage k)).read (rowRight i-rowLeft i) (referenceAddress (rowLeft i) k) ≤
      ((fee k*(rowRight i-416):ℕ):ℤ)) :
    stage k≤cap ∧ rowClaim (rowLeft i) (rowRight i) k fee stage limits := by
  have room := (observation_geometry live used within active below).2
  have score : stageLevel (stage k)≤k := by
    by_cases early : k<stageLevel cap
    · exact eligible early
    · exact (stageLevel_mono used).trans (Nat.le_of_not_gt early)
  exact ⟨used,used.trans (within.trans (by decide)),score,room,receipt⟩

private def receiptLevel (i : ℕ) : ℕ := if i=0 then 0 else Layout.level i

private theorem receiptLevel_eq (i : ℕ) : receiptLevel i=stageLevel i := by
  by_cases zero : i=0
  · subst i
    rfl
  · rw [receiptLevel,ite_eq_right zero,stageLevel_eq_layout (by omega)]

def checkEarlyEligibility (cap : ℕ) (stage : ℕ → ℕ) : Bool :=
  (List.range' 1664 (receiptLevel cap-1664)).all fun k => decide (receiptLevel (stage k)≤k)

theorem checkRowThrough_of_receipts {i cap : ℕ} {fee stage : ℕ → ℕ} {limits : ℕ → Limits}
    (live : i<442) (within : cap≤WitnessMap.horizon)
    (eligibility : checkEarlyEligibility cap stage=true)
    (bounded : ∀ k, 1664≤k → k<rowRight i-416 → stage k≤cap)
    (receipt : ∀ k, 1664≤k → k<rowRight i-416 →
      (limits (stage k)).read (rowRight i-rowLeft i) (referenceAddress (rowLeft i) k) ≤
        ((fee k*(rowRight i-416):ℕ):ℤ)) :
    checkRowThrough (rowLeft i) (rowRight i) cap fee stage limits=true := by
  apply List.all_eq_true.mpr
  intro k member
  obtain ⟨active,bound⟩ := List.mem_range'_1.mp member
  have below : k<rowRight i-416 := by omega
  apply decide_eq_true
  refine rowClaim_of_receipt live within active below (bounded k active below) ?_ (receipt k active below)
  intro early
  have past : k<receiptLevel cap := by simpa only [receiptLevel_eq cap] using early
  have offset : k<1664+(receiptLevel cap-1664) := by omega
  have tested : k∈List.range' 1664 (receiptLevel cap-1664) :=
    List.mem_range'_1.mpr ⟨active,offset⟩
  rw [←receiptLevel_eq]
  exact of_decide_eq_true (List.all_eq_true.mp eligibility k tested)

#print axioms centeredDebit_of_components
#print axioms observation_geometry
#print axioms rowClaim_of_receipt
#print axioms checkRowThrough_of_receipts

end OppermannP2.HalfTerminalFive
