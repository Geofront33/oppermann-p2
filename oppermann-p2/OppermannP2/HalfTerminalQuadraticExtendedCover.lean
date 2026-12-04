import OppermannP2.HalfTerminalQuadraticRebate800WideGeometry

/-! Coverage and integer margins of the 99-row score profile. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover

open HalfJoint LegendreP2.FiniteSieve
open Rebate800WideRows (Row)
open private coversThrough cover_of_check cachedBase cachedBase_eq from
  OppermannP2.HalfTerminalQuadraticRebate800WideGeometry
open Lean Elab Term

private structure Receipt where
  coveredRow : Row
  gross : ℕ
  square : ℕ
  margin : ℕ

elab "extendedCoverReceipts%" : term => do
  let some source := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing extended-cover source directory"
  let archive := source / ".." /
    "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/affine-path-scout"
  let lines ← IO.FS.lines (archive / "cover99-square192.tsv")
  let mut entries := #[]
  for line in lines do
    let some [lo, hi, gross, square, debit, margin] := (line.splitOn "\t").mapM String.toNat?
      | throwError "invalid extended-cover row {line}"
    let coveredRow := mkApp3 (mkConst ``Row.mk) (mkRawNatLit lo) (mkRawNatLit hi) (mkRawNatLit debit)
    entries := entries.push
      (mkApp4 (mkConst ``Receipt.mk) coveredRow (mkRawNatLit gross) (mkRawNatLit square) (mkRawNatLit margin))
  Meta.mkListLit (mkConst ``Receipt) entries.toList

private def receipts : List Receipt := extendedCoverReceipts%

def rows : List Row := receipts.map Receipt.coveredRow

def squareWord (hi : ℕ) : ℕ := LegendreP2.Elementary.up (2^44*192) (10000*(hi-400))+1

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

theorem row_count : rows.length = 99 := by decide +kernel

theorem row_cover {n : ℕ} (band : InFiniteScore 29504 31296 n) :
    ∃ r ∈ rows, InFiniteScore r.lo r.hi n :=
  cover_of_check (by decide +kernel) band (by decide +kernel)

def rowAt (i : Fin 99) : Row := rows.get (Fin.cast row_count.symm i)

theorem rowAt_mem (i : Fin 99) : rowAt i ∈ rows := List.get_mem _ _

theorem rowAt_cover {n : ℕ} (band : InFiniteScore 29504 31296 n) :
    ∃ i : Fin 99, InFiniteScore (rowAt i).lo (rowAt i).hi n := by
  obtain ⟨r, listed, covered⟩ := row_cover band
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp listed
  exact ⟨Fin.cast row_count i, by simpa [rowAt] using covered⟩

private def Receipt.checked (entry : Receipt) : Prop :=
  let r := entry.coveredRow
  29504 ≤ r.lo ∧ r.lo < r.hi ∧ r.hi ≤ 31296 ∧ r.hi ≤ r.lo+51 ∧
    entry.gross = grossWord (cachedBase r.lo) r.hi (r.hi-400) ∧
    entry.square = squareWord r.hi ∧
    r.debit+entry.square+entry.margin = entry.gross ∧ 3060567 ≤ entry.margin

private noncomputable instance (entry : Receipt) : Decidable entry.checked := by
  unfold Receipt.checked
  infer_instance

private theorem checked : receipts.all (fun entry => decide entry.checked) = true := by
  decide +kernel

theorem row_bounds {r : Row} (listed : r ∈ rows) :
    29504 ≤ r.lo ∧ r.lo < r.hi ∧ r.hi ≤ 31296 ∧ r.hi ≤ r.lo+51 ∧
      r.debit + squareWord r.hi + 3060567 ≤ grossWord (baseWord r.lo) r.hi (r.hi-400) := by
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp listed
  obtain ⟨lower, order, upper, span, gross, square, balance, reserve⟩ :=
    show entry.checked from of_decide_eq_true (List.all_eq_true.mp checked entry present)
  refine ⟨lower, order, upper, span, ?_⟩
  rw [← cachedBase_eq, ← gross, ← square]
  omega

theorem rowAt_bounds (i : Fin 99) :
    let r := rowAt i
    29504 ≤ r.lo ∧ r.lo < r.hi ∧ r.hi ≤ 31296 ∧ r.hi ≤ r.lo+51 ∧
      r.debit + squareWord r.hi + 3060567 ≤ grossWord (baseWord r.lo) r.hi (r.hi-400) :=
  row_bounds (rowAt_mem i)

theorem rowAt_room (i : Fin 99) :
    let r := rowAt i
    r.debit + squareWord r.hi < grossWord (baseWord r.lo) r.hi (r.hi-400) := by
  have reserve := (rowAt_bounds i).2.2.2.2
  dsimp only
  omega

theorem minimum_attained :
    let r := rowAt 82
    r.lo = 31219 ∧ r.hi = 31225 ∧
      r.debit + squareWord r.hi + 3060567 = grossWord (baseWord r.lo) r.hi (r.hi-400) := by
  dsimp only
  rw [← cachedBase_eq]
  decide +kernel

#print axioms row_count
#print axioms rowAt_cover
#print axioms rowAt_bounds
#print axioms rowAt_room
#print axioms minimum_attained

end OppermannP2.HalfTerminalQuadratic.ExtendedCover
