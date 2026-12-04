import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1168
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff511
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1168. -/

namespace OppermannP2.D9Terminal.H1168

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1168

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff511.output

private def lowerLane : ℕ := packedLowerTail% physical, 4882
private def topLane : ℕ := packedUpperTail% physical, 7071

def rough (h : ℕ) : ℕ := roughRead lowerLane 4882 h
def top (h : ℕ) : ℕ := topRead topLane 7071 h 2269 547

theorem rough_checked {h : ℕ} (last : h<1170) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1170) :
    (∑ i∈Ico 547 568,markedBitWords (expandQuarter physical) (offset h) 511 2269 i) ≤ top h :=
  top_le (start:=7071) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal511Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint511
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-511 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal511Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 511=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint511

open Lean Elab Term in
elab "terminal511Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper511 : ℕ := terminal511Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 511 2269 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-127]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-127]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper511⟩ 511 2269 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper511 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper511⟩ 511 2269 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 127 start,harmonic i)=a) (room : 127≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 127 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 127 32=1485077693275 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 127 159, harmonic i)=1485077693275 :=
  (harmonicGroup_eq 127 32).trans part0

private theorem part1 : harmonicGroup 159 32=1163151697733 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 127 191, harmonic i)=2648229391008 :=
  append_harmonic 159 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 191 32=930045611288 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 127 223, harmonic i)=3578275002296 :=
  append_harmonic 191 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 223 32=778164379566 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 127 255, harmonic i)=4356439381862 :=
  append_harmonic 223 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 255 32=681947017059 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 127 287, harmonic i)=5038386398921 :=
  append_harmonic 255 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 287 32=610831413957 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 127 319, harmonic i)=5649217812878 :=
  append_harmonic 287 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 319 32=540260895444 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 127 351, harmonic i)=6189478708322 :=
  append_harmonic 319 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 351 32=465612310599 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 127 383, harmonic i)=6655091018921 :=
  append_harmonic 351 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 383 32=397906946898 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 127 415, harmonic i)=7052997965819 :=
  append_harmonic 383 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 415 32=346026226698 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 127 447, harmonic i)=7399024192517 :=
  append_harmonic 415 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 447 32=271556935133 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 127 479, harmonic i)=7670581127650 :=
  append_harmonic 447 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 479 32=231175963978 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 127 511, harmonic i)=7901757091628 :=
  append_harmonic 479 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 511 32=209394952918 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 127 543, harmonic i)=8111152044546 :=
  append_harmonic 511 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 543 4=23493668987 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 127 547, harmonic i)=8134645713533 :=
  append_harmonic 543 4 harmonicPrefix12 (by decide) part13

theorem harmonic_exact : (∑ i∈Ico 127 547,harmonic i)=8134645713533 :=
  harmonicPrefix13

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1168)) 44904173385+420

theorem positive_height {h : ℕ} (first : 1168≤ h) (last : h<1170) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2269/scale:ℕ):ℤ) -
      ((8134645713533+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 511 scale+40547681444 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1168
