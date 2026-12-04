import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1253
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff549
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1253. -/

namespace OppermannP2.D9Terminal.H1253

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1253

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff549.output

private def lowerLane : ℕ := packedLowerTail% physical, 4704
private def topLane : ℕ := packedUpperTail% physical, 7061

def rough (h : ℕ) : ℕ := roughRead lowerLane 4704 h
def top (h : ℕ) : ℕ := topRead topLane 7061 h 2437 589

theorem rough_checked {h : ℕ} (last : h<1259) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1259) :
    (∑ i∈Ico 589 610,markedBitWords (expandQuarter physical) (offset h) 549 2437 i) ≤ top h :=
  top_le (start:=7061) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal549Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint549
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-549 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal549Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 549=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint549

open Lean Elab Term in
elab "terminal549Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper549 : ℕ := terminal549Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 549 2437 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-137]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-137]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper549⟩ 549 2437 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper549 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper549⟩ 549 2437 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 137 start,harmonic i)=a) (room : 137≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 137 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 137 32=1413925569309 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 137 169, harmonic i)=1413925569309 :=
  (harmonicGroup_eq 137 32).trans part0

private theorem part1 : harmonicGroup 169 32=1105537074733 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 137 201, harmonic i)=2519462644042 :=
  append_harmonic 169 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 201 32=892805377990 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 137 233, harmonic i)=3412268022032 :=
  append_harmonic 201 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 233 32=750846113516 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 137 265, harmonic i)=4163114135548 :=
  append_harmonic 233 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 265 32=657804356251 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 137 297, harmonic i)=4820918491799 :=
  append_harmonic 265 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 297 32=590753085376 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 137 329, harmonic i)=5411671577175 :=
  append_harmonic 297 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 329 32=532193832454 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 137 361, harmonic i)=5943865409629 :=
  append_harmonic 329 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 361 32=465724855987 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 137 393, harmonic i)=6409590265616 :=
  append_harmonic 361 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 393 32=403923190237 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 137 425, harmonic i)=6813513455853 :=
  append_harmonic 393 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 425 32=350780804708 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 137 457, harmonic i)=7164294260561 :=
  append_harmonic 425 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 457 32=304157130577 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 137 489, harmonic i)=7468451391138 :=
  append_harmonic 457 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 489 32=238742527102 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 137 521, harmonic i)=7707193918240 :=
  append_harmonic 489 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 521 32=211269614761 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 137 553, harmonic i)=7918463533001 :=
  append_harmonic 521 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 553 32=192713207613 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 137 585, harmonic i)=8111176740614 :=
  append_harmonic 553 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 585 4=21233713883 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 137 589, harmonic i)=8132410454497 :=
  append_harmonic 585 4 harmonicPrefix13 (by decide) part14

theorem harmonic_exact : (∑ i∈Ico 137 589,harmonic i)=8132410454497 :=
  harmonicPrefix14

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1253)) 39311294455+452

theorem positive_height {h : ℕ} (first : 1253≤ h) (last : h<1259) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2437/scale:ℕ):ℤ) -
      ((8132410454497+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 549 scale+39280699945 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1253
