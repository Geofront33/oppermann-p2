import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9QuarterReadouts
import OppermannP2.Analytic.D9CoarseLevels592ThreeQuarterMixed
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff256
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 592. -/

namespace OppermannP2.D9Terminal.H592ThreeQuarterMixed

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from OppermannP2.Analytic.D9CoarseLevels592ThreeQuarterMixed

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff256.output

private def lowerLane : ℕ := packedLowerTail% physical, 6032
private def topLane : ℕ := packedUpperTail% physical, 7109

def rough (a : ℕ) : ℕ := QuarterReadouts.roughRead lowerLane 6032 a
def top (a : ℕ) : ℕ := QuarterReadouts.topRead topLane 7109 a 1159 269

theorem rough_checked {a : ℕ} (last : a<2378) :
    scale-expandQuarter physical false (scoreOffset a)=rough a :=
  QuarterReadouts.rough_eq (by rfl) (by unfold scoreOffset; omega)

theorem top_checked {a : ℕ} (last : a<2378) :
    (∑ i∈Ico 269 290,markedBitWords (expandQuarter physical) (scoreOffset a) 256 1159 i) ≤ top a :=
  QuarterReadouts.top_le (start:=7109) (by rfl) (by unfold scoreOffset; omega) (by decide)

open Lean Elab Term in
elab "terminal256Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint256
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-256 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal256Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 256=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint256

open Lean Elab Term in
elab "terminal256Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper256 : ℕ := terminal256Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 256 1159 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-64]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-64]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper256⟩ 256 1159 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper256 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper256⟩ 256 1159 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 64 start,harmonic i)=a) (room : 64≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 64 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 64 32=2674889653589 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 64 96, harmonic i)=2674889653589 :=
  (harmonicGroup_eq 64 32).trans part0

private theorem part1 : harmonicGroup 96 32=1701951159796 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 64 128, harmonic i)=4376840813385 :=
  append_harmonic 96 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 128 32=1286520523772 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 64 160, harmonic i)=5663361337157 :=
  append_harmonic 128 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 160 32=1001953702522 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 64 192, harmonic i)=6665315039679 :=
  append_harmonic 160 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 192 32=738822675519 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 64 224, harmonic i)=7404137715198 :=
  append_harmonic 192 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 224 32=523979383706 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 64 256, harmonic i)=7928117098904 :=
  append_harmonic 224 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 256 13=194567617800 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 64 269, harmonic i)=8122684716704 :=
  append_harmonic 256 13 harmonicPrefix5 (by decide) part6

theorem harmonic_exact : (∑ i∈Ico 64 269,harmonic i)=8122684716704 :=
  harmonicPrefix6



#print axioms harmonic_exact

end OppermannP2.D9Terminal.H592ThreeQuarterMixed
