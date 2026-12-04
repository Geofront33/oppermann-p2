import OppermannP2.HalfTerminalQuadraticStock64MiddleBudget
import OppermannP2.HalfTerminalQuadraticLatePackedArchive

/-! Kernel-check the middle block sums for all 99 height rows. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open Lean Elab Term OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 45000

elab "stock64MiddleCaps%" : term => do
  let some source := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing the stock64 middle ledger source directory"
  let file := source / "../data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/affine-path-scout/stock64/head-affine192/prefix-seam.tsv"
  let lines ← IO.FS.lines file
  unless lines.size = 99 do throwError "unexpected number of head ledger rows"
  let caps ← lines.mapM fun line => do
    let some [_, _, _, _, _, _, _, _, middle, _] := (line.splitOn "\t").mapM String.toNat?
      | throwError "invalid head ledger row {line}"
    return mkRawNatLit middle
  Meta.mkArrayLit (mkConst ``Nat) caps.toList

private def middleCaps : Array ℕ := stock64MiddleCaps%

def groupedMiddleCap (i : Fin 99) : ℕ := middleCaps[i.val]!

private def middleCheck (index : ℕ) : Bool :=
  if live : index < 99 then
    (middleDebitAcrossPhases ⟨index,live⟩).any
      (fun debit => decide (debit ≤ groupedMiddleCap ⟨index,live⟩))
  else false

private def CheckedRows (first last : ℕ) : Prop :=
  ∀ i, first ≤ i → i < last → middleCheck i = true

private theorem checkedRows_of_range (first count : ℕ)
    (checked : (List.range' first count).all middleCheck = true) : CheckedRows first (first+count) := by
  intro i start stop
  exact List.all_eq_true.mp checked i (List.mem_range'.mpr ⟨i-first,by omega,by omega⟩)

private theorem CheckedRows.append {first middle last : ℕ}
    (left : CheckedRows first middle) (right : CheckedRows middle last) : CheckedRows first last := by
  intro i start stop
  by_cases early : i < middle
  · exact left i start early
  · exact right i (Nat.le_of_not_gt early) stop

-- Separate kernel normalizations bound peak memory while keeping one Lean module.
local macro "middlePage%" first:num : term => do
  let label := Syntax.mkStrLit s!"Grouped middle rows {first.getNat} to {first.getNat+2}"
  `(checkedRows_of_range $first 3 (lateStockEq% $label))

private theorem firstChecked : CheckedRows 0 3 := middlePage% 0

private theorem allChecked : CheckedRows 0 99 :=
  firstChecked
    |>.append (middlePage% 3)
    |>.append (middlePage% 6)
    |>.append (middlePage% 9)
    |>.append (middlePage% 12)
    |>.append (middlePage% 15)
    |>.append (middlePage% 18)
    |>.append (middlePage% 21)
    |>.append (middlePage% 24)
    |>.append (middlePage% 27)
    |>.append (middlePage% 30)
    |>.append (middlePage% 33)
    |>.append (middlePage% 36)
    |>.append (middlePage% 39)
    |>.append (middlePage% 42)
    |>.append (middlePage% 45)
    |>.append (middlePage% 48)
    |>.append (middlePage% 51)
    |>.append (middlePage% 54)
    |>.append (middlePage% 57)
    |>.append (middlePage% 60)
    |>.append (middlePage% 63)
    |>.append (middlePage% 66)
    |>.append (middlePage% 69)
    |>.append (middlePage% 72)
    |>.append (middlePage% 75)
    |>.append (middlePage% 78)
    |>.append (middlePage% 81)
    |>.append (middlePage% 84)
    |>.append (middlePage% 87)
    |>.append (middlePage% 90)
    |>.append (middlePage% 93)
    |>.append (middlePage% 96)

private theorem middle_budget_of_check (i : Fin 99) (h : middleCheck i.val = true) :
    middleHeadCharge (middlePrice i) ≤ groupedMiddleCap i := by
  rw [middleCheck, dite_eq_left i.isLt] at h
  cases receipt : middleDebitAcrossPhases i with
  | none => rw [receipt] at h; contradiction
  | some cap =>
    rw [receipt, Option.any_some] at h
    exact (middle_debit_across_phases_sound i receipt).trans (of_decide_eq_true h)

theorem grouped_middle_budget (i : Fin 99) : middleHeadCharge (middlePrice i) ≤ groupedMiddleCap i :=
  middle_budget_of_check i (allChecked i.val (Nat.zero_le _) i.isLt)

#print axioms grouped_middle_budget

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
