import OppermannP2.HalfTerminalQuadraticStock64PrefixAffine
import OppermannP2.HalfTerminalQuadraticLatePackedArchive

/-! Check the sign of successive archived prices at one height per shared endpoint pair. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open Lean Elab Term
open OrdinaryPackedRuns
open Rebate800RightEndpoints (BandColumn Endpoint)
open Rebate800WideRows (headColumn)
open private Selection Selection.stop Selection.index select prefixRuns prefixFirst from
  OppermannP2.HalfTerminalQuadraticStock64Prefix

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option exponentiation.threshold 45000

elab "stock64PrefixHeights%" : term => do
  let some source := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing the old prefix source directory"
  let file := source /
    "../data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/affine-path-scout/cover99-square192.tsv"
  let lines ← IO.FS.lines file
  unless lines.size = 99 do throwError "unexpected prefix height row count"
  let mut word := 0
  for i in [:lines.size] do
    let some hi := (lines[i]!.splitOn "\t")[1]?.bind String.toNat?
      | throwError "invalid prefix height at row {i}"
    unless 400 ≤ hi && hi < 2^16 do throwError "prefix height is out of range"
    word := word ||| ((hi-400) <<< (16*i))
  return mkRawNatLit word

private def heightWord : ℕ := stock64PrefixHeights%
private def fastHeight (i : ℕ) : ℕ := (heightWord >>> (16*i)) % 2^16

private theorem fastHeight_correct : ∀ i : Fin 99, fastHeight i.val = (rowAt i).hi-400 := by
  decide +kernel

private theorem height_mono : Monotone (fun i => (rowAt i).hi-400) :=
  Fin.monotone_iff_le_succ.mpr (by decide +kernel)

def checkNumeratorOrder (older newer : Endpoint) (k first last : ℕ) : Bool :=
  let worst := if newer.hard ≤ older.hard then first else last
  decide (prefixNumerator newer (k+1) worst ≤ prefixNumerator older k worst)

theorem numeratorOrder_of_check {older newer : Endpoint} {k first Y last : ℕ}
    (lower : first ≤ Y) (upper : Y ≤ last)
    (checked : checkNumeratorOrder older newer k first last = true) :
    prefixNumerator newer (k+1) Y ≤ prefixNumerator older k Y := by
  have lo : (first:ℤ) ≤ Y := by exact_mod_cast lower
  have hi : (Y:ℤ) ≤ last := by exact_mod_cast upper
  unfold checkNumeratorOrder at checked
  split at checked
  · rename_i increasing
    have left := of_decide_eq_true checked
    have rise := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr increasing)
    unfold prefixNumerator at *
    nlinarith only [left, rise]
  · rename_i decreasing
    have right := of_decide_eq_true checked
    have fall := mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (le_of_not_ge decreasing))
    unfold prefixNumerator at *
    nlinarith only [right, fall]

private def advance (stop : ℕ) (entry : Selection) (rest : List Selection) : List Selection :=
  if stop = Selection.stop entry then rest else entry :: rest

private theorem select_advance {i stop : ℕ} {entry : Selection} {rest : List Selection}
    (later : stop ≤ i) : select i (advance stop entry rest) = select i (entry :: rest) := by
  unfold advance
  split
  · rename_i boundary
    rw [select, ite_eq_right (by omega)]
  · rfl

private def checkPairRuns (older newer : ℕ → Endpoint) (k : ℕ) :
    ℕ → ℕ → List Selection → List Selection → Bool
  | steps+1, start, a :: left, b :: right =>
    let stop := min (Selection.stop a) (Selection.stop b)
    decide (start < stop ∧ stop ≤ 99) &&
      checkNumeratorOrder (older (Selection.index a)) (newer (Selection.index b)) k
        (fastHeight start) (fastHeight (stop-1)) &&
      (stop == 99 || checkPairRuns older newer k steps stop (advance stop a left) (advance stop b right))
  | _, _, _, _ => false

private theorem height_bounds {start stop : ℕ} {i : Fin 99} (lo : start ≤ i.val)
    (hi : i.val < stop) (fit : stop ≤ 99) :
    fastHeight start ≤ (rowAt i).hi-400 ∧ (rowAt i).hi-400 ≤ fastHeight (stop-1) := by
  let a : Fin 99 := ⟨start,by omega⟩
  let b : Fin 99 := ⟨stop-1,by omega⟩
  exact ⟨(fastHeight_correct a).le.trans (height_mono lo),
    (height_mono (show i.val≤b.val by dsimp [b]; omega)).trans (fastHeight_correct b).symm.le⟩

private theorem pairRuns_sound {older newer : ℕ → Endpoint} {k steps start : ℕ}
    {left right : List Selection} {i : Fin 99} (begins : start ≤ i.val)
    (checked : checkPairRuns older newer k steps start left right=true) :
    prefixNumerator (newer (select i.val right)) (k+1) ((rowAt i).hi-400) ≤
      prefixNumerator (older (select i.val left)) k ((rowAt i).hi-400) := by
  induction steps generalizing start left right with
  | zero => cases left <;> contradiction
  | succ steps ih =>
    cases left with
    | nil => contradiction
    | cons a left =>
      cases right with
      | nil => contradiction
      | cons b right =>
        simp only [checkPairRuns, Bool.and_eq_true, decide_eq_true_eq] at checked
        obtain ⟨⟨⟨_,fit⟩,order⟩,cases⟩ := checked
        let stop := min (Selection.stop a) (Selection.stop b)
        by_cases inner : i.val < stop
        · obtain ⟨lower,upper⟩ := height_bounds begins inner fit
          have h₁ : i.val < Selection.stop a := inner.trans_le (min_le_left _ _)
          have h₂ : i.val < Selection.stop b := inner.trans_le (min_le_right _ _)
          rw [select,select,ite_eq_left h₁,ite_eq_left h₂]
          exact numeratorOrder_of_check lower upper order
        · have later := Nat.le_of_not_gt inner
          have notEnd : stop ≠ 99 := by have := i.isLt; omega
          have firstFalse : (stop == 99)=false := by
            cases h : stop == 99
            · rfl
            · exact False.elim (notEnd (beq_iff_eq.mp h))
          change ((stop == 99) || checkPairRuns older newer k steps stop (advance stop a left)
            (advance stop b right))=true at cases
          have afterward := show checkPairRuns older newer k steps stop (advance stop a left)
              (advance stop b right)=true by simpa only [firstFalse,Bool.false_or] using cases
          simpa only [select_advance later] using ih later afterward

def columnsDecrease (k : ℕ) : Bool :=
  let old := headColumn k
  let next := headColumn (k+1)
  checkPairRuns (fun j => (old.band j).point) (fun j => (next.band j).point) k 198 0
    (prefixRuns (k-prefixFirst)) (prefixRuns (k+1-prefixFirst))

theorem prefixNumerator_decrease_of_check (i : Fin 99) {k : ℕ}
    (verified : columnsDecrease k = true) :
    prefixNumerator (prefixPoint i (k+1)) (k+1) ((rowAt i).hi-400) ≤
      prefixNumerator (prefixPoint i k) k ((rowAt i).hi-400) :=
  pairRuns_sound (i:=i) (Nat.zero_le _) verified

theorem prefixFee_decrease_of_check (i : Fin 99) {k : ℕ} (lo : 1600 ≤ k) (hi : k+1<5633)
    (verified : columnsDecrease k=true) : prefixFee i (k+1) ≤ prefixFee i k := by
  apply prefixFee_le_of_affine_order i (by omega) hi lo (by omega)
  exact prefixNumerator_decrease_of_check i verified

#print axioms prefixFee_decrease_of_check

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
