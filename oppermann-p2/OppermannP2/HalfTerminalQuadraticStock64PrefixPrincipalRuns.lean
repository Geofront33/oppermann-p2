import OppermannP2.HalfTerminalQuadraticStock64PrefixAffine
import OppermannP2.HalfTerminalQuadraticPackedPrincipal

/-! Use the archived endpoint-selection runs as the events of the principal scan. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open Rebate800RightEndpoints (BandColumn Endpoint)
open Rebate800WideRows (headColumn)
open PackedPrincipal (RunBounds)
open private Selection Selection.stop Selection.index select checkRuns prefixFirst prefixCount prefixRuns
  prefixCheck prefixChecked from OppermannP2.HalfTerminalQuadraticStock64Prefix
open private lane signedLane from OppermannP2.HalfTerminalQuadraticRebate800BandTape

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

private theorem ordered_of_check {k first : ℕ} {col : BandColumn} {runs : List Selection}
    (checked : checkRuns k col first runs = true) : RunBounds Selection.stop 99 first runs := by
  induction runs generalizing first with
  | nil => exact beq_iff_eq.mp checked
  | cons a rest ih =>
    simp only [checkRuns, Bool.and_eq_true, decide_eq_true_eq] at checked
    exact ⟨checked.1.1.1.1.1.le, checked.1.1.1.1.2, ih checked.2⟩

private theorem prefix_runs_ordered {k : ℕ} (first : 1600 ≤ k) (last : k < 5633) :
    RunBounds Selection.stop 99 0 (prefixRuns (k-prefixFirst)) := by
  have idx : k-prefixFirst < prefixCount := by unfold prefixFirst prefixCount; omega
  have checked := prefixChecked (k-prefixFirst) (Nat.zero_le _) idx
  have offset : prefixFirst+(k-prefixFirst)=k := by unfold prefixFirst; omega
  unfold prefixCheck at checked
  rw [offset] at checked
  generalize headColumn k = column at checked
  cases column
  exact ordered_of_check checked

private theorem selected_value {col : BandColumn} (f : Endpoint → ℕ) {first : ℕ} {runs : List Selection}
    (ordered : RunBounds Selection.stop 99 first runs) {i : ℕ} (begins : first ≤ i) (live : i < 99) :
    PackedPrincipal.valueAt Selection.stop (fun r => f (col.band (Selection.index r)).point) i runs =
      f (col.band (select i runs)).point := by
  induction runs generalizing first with
  | nil => change first=99 at ordered; omega
  | cons a rest ih =>
    by_cases before : i < Selection.stop a
    · simp only [PackedPrincipal.valueAt, select, ite_eq_left before]
    · simp only [PackedPrincipal.valueAt, select, ite_eq_right before]
      exact ih ordered.2.2 (Nat.le_of_not_gt before)

/-- One scalar per run, accumulated into all the requesting rows at once. -/
def prefixPack (k : ℕ) (f : Endpoint → ℕ) : ℕ :=
  let col := headColumn k
  PackedPrincipal.packRuns Selection.stop (fun r => f (col.band (Selection.index r)).point) 0 (prefixRuns (k-prefixFirst))

theorem prefixPack_eq (k : ℕ) (f : Endpoint → ℕ) (first : 1600 ≤ k) (last : k < 5633) :
    prefixPack k f = PackedPrincipal.pack 99 (fun i => f (prefixPoint (Fin.ofNat 99 i) k)) := by
  have ordered := prefix_runs_ordered first last
  rw [prefixPack, PackedPrincipal.packRuns_eq _ ordered]
  simp only [Nat.zero_le, ite_true, PackedPrincipal.pack]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [selected_value f ordered (Nat.zero_le _) hi]
  have same : (Fin.ofNat 99 i).val = i := Nat.mod_eq_of_lt hi
  simp only [prefixPoint, prefixIndex, same]

private theorem signedLane_bounds (record offset : ℕ) : -(2^63:ℤ) ≤ signedLane record offset ∧
    signedLane record offset < 2^63 := by
  have small : lane record offset 64 < 2^64 := Nat.mod_lt _ (by decide)
  dsimp only [signedLane]
  split_ifs <;> omega

theorem prefixPoint_bounds (i : Fin 99) (k : ℕ) :
    |(prefixPoint i k).hard| ≤ (2^63:ℤ) ∧ |(prefixPoint i k).mark| ≤ (2^63:ℤ) ∧
    (prefixPoint i k).address < 2^16 := by
  unfold prefixPoint BandColumn.band
  have hard := signedLane_bounds (lane (headColumn k).records (176*prefixIndex i k) 176) 48
  have mark := signedLane_bounds (lane (headColumn k).records (176*prefixIndex i k) 176) 112
  exact ⟨abs_le.mpr ⟨hard.1,hard.2.le⟩, abs_le.mpr ⟨mark.1,mark.2.le⟩, Nat.mod_lt _ (by decide)⟩

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
