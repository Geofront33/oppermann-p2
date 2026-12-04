import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.Analytic.D9CoarseLevels926Wide
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff374
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 926. -/

namespace OppermannP2.D9Terminal.H926Wide

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from OppermannP2.Analytic.D9CoarseLevels926Wide

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff374.output

private def lowerLane : ℕ := packedLowerTail% physical, 5368
private def topLane : ℕ := packedUpperTail% physical, 7113

def rough (h : ℕ) : ℕ := roughRead lowerLane 5368 h
def top (h : ℕ) : ℕ := topRead topLane 7113 h 1826 436

theorem rough_checked {h : ℕ} (last : h<927) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<927) :
    (∑ i∈Ico 436 457,markedBitWords (expandQuarter physical) (offset h) 374 1826 i) ≤ top h :=
  top_le (start:=7113) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal374H926WideSnapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint374
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-374 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal374H926WideSnapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 374=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint374

open Lean Elab Term in
elab "terminal374H926WideUpper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper374 : ℕ := terminal374H926WideUpper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 374 1826 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-93]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-93]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper374⟩ 374 1826 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper374 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper374⟩ 374 1826 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 93 start,harmonic i)=a) (room : 93≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 93 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 93 32=1969594741944 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 93 125, harmonic i)=1969594741944 :=
  (harmonicGroup_eq 93 32).trans part0

private theorem part1 : harmonicGroup 125 32=1413938249815 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 93 157, harmonic i)=3383532991759 :=
  append_harmonic 125 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 157 32=1058857851343 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 93 189, harmonic i)=4442390843102 :=
  append_harmonic 157 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 189 32=838731445151 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 93 221, harmonic i)=5281122288253 :=
  append_harmonic 189 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 221 32=711099244391 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 93 253, harmonic i)=5992221532644 :=
  append_harmonic 221 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 253 32=609102722876 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 93 285, harmonic i)=6601324255520 :=
  append_harmonic 253 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 285 32=506841453962 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 93 317, harmonic i)=7108165709482 :=
  append_harmonic 285 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 317 32=413935232106 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 93 349, harmonic i)=7522100941588 :=
  append_harmonic 317 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 349 32=321776192073 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 93 381, harmonic i)=7843877133661 :=
  append_harmonic 349 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 381 32=276516053919 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 93 413, harmonic i)=8120393187580 :=
  append_harmonic 381 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 413 23=190060811847 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 93 436, harmonic i)=8310453999427 :=
  append_harmonic 413 23 harmonicPrefix9 (by decide) part10

theorem harmonic_exact : (∑ i∈Ico 93 436,harmonic i)=8310453999427 :=
  harmonicPrefix10

def spatialLimit (h : ℕ) : ℕ := 213903760529



#print axioms harmonic_exact

end OppermannP2.D9Terminal.H926Wide
