import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.Analytic.D9CoarseLevels916
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff370
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 916. -/

namespace OppermannP2.D9Terminal.H916

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from OppermannP2.Analytic.D9CoarseLevels916

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff370.output

private def lowerLane : ℕ := packedLowerTail% physical, 5380
private def topLane : ℕ := packedUpperTail% physical, 7093

def rough (h : ℕ) : ℕ := roughRead lowerLane 5380 h
def top (h : ℕ) : ℕ := topRead topLane 7093 h 1794 428

theorem rough_checked {h : ℕ} (last : h<921) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<921) :
    (∑ i∈Ico 428 449,markedBitWords (expandQuarter physical) (offset h) 370 1794 i) ≤ top h :=
  top_le (start:=7093) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal370Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint370
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-370 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal370Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 370=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint370

open Lean Elab Term in
elab "terminal370Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper370 : ℕ := terminal370Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 370 1794 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-92]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-92]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper370⟩ 370 1794 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper370 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper370⟩ 370 1794 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 92 start,harmonic i)=a) (room : 92≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 92 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 92 32=1983992708030 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 92 124, harmonic i)=1983992708030 :=
  (harmonicGroup_eq 92 32).trans part0

private theorem part1 : harmonicGroup 124 32=1418588671753 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 92 156, harmonic i)=3402581379783 :=
  append_harmonic 124 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 156 32=1059689772700 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 92 188, harmonic i)=4462271152483 :=
  append_harmonic 156 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 188 32=839656816369 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 92 220, harmonic i)=5301927968852 :=
  append_harmonic 188 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 220 32=713774730882 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 92 252, harmonic i)=6015702699734 :=
  append_harmonic 220 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 252 32=605861991783 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 92 284, harmonic i)=6621564691517 :=
  append_harmonic 252 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 284 32=500520819171 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 92 316, harmonic i)=7122085510688 :=
  append_harmonic 284 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 316 32=404761769001 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 92 348, harmonic i)=7526847279689 :=
  append_harmonic 316 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 348 32=312020458004 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 92 380, harmonic i)=7838867737693 :=
  append_harmonic 348 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 380 32=269856569826 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 92 412, harmonic i)=8108724307519 :=
  append_harmonic 380 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 412 16=125559637954 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 92 428, harmonic i)=8234283945473 :=
  append_harmonic 412 16 harmonicPrefix9 (by decide) part10

theorem harmonic_exact : (∑ i∈Ico 92 428,harmonic i)=8234283945473 :=
  harmonicPrefix10

def spatialLimit (h : ℕ) : ℕ := 97970834015

theorem positive_height {h : ℕ} (first : 916≤ h) (last : h<921) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 1794/scale:ℕ):ℤ) -
      ((8234283945473+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 370 scale+139796393001 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H916
