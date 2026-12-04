import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.Analytic.D9CoarseLevels1108
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff447
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1108. -/

namespace OppermannP2.D9Terminal.H1108

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from OppermannP2.Analytic.D9CoarseLevels1108

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff447.output

private def lowerLane : ℕ := packedLowerTail% physical, 4988
private def topLane : ℕ := packedUpperTail% physical, 7089

def rough (h : ℕ) : ℕ := roughRead lowerLane 4988 h
def top (h : ℕ) : ℕ := topRead topLane 7089 h 2182 525

theorem rough_checked {h : ℕ} (last : h<1117) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1117) :
    (∑ i∈Ico 525 546,markedBitWords (expandQuarter physical) (offset h) 447 2182 i) ≤ top h :=
  top_le (start:=7089) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal447Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint447
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-447 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal447Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 447=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint447

open Lean Elab Term in
elab "terminal447Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper447 : ℕ := terminal447Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 447 2182 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-111]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-111]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper447⟩ 447 2182 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper447 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper447⟩ 447 2182 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 111 start,harmonic i)=a) (room : 111≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 111 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 111 32=1683785420284 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 111 143, harmonic i)=1683785420284 :=
  (harmonicGroup_eq 111 32).trans part0

private theorem part1 : harmonicGroup 143 32=1280014798886 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 111 175, harmonic i)=2963800219170 :=
  append_harmonic 143 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 175 32=988365782739 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 111 207, harmonic i)=3952166001909 :=
  append_harmonic 175 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 207 32=794086020908 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 111 239, harmonic i)=4746252022817 :=
  append_harmonic 207 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 239 32=664928417177 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 111 271, harmonic i)=5411180439994 :=
  append_harmonic 239 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 271 32=585376890349 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 111 303, harmonic i)=5996557330343 :=
  append_harmonic 271 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 303 32=513514711268 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 111 335, harmonic i)=6510072041611 :=
  append_harmonic 303 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 335 32=440146825521 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 111 367, harmonic i)=6950218867132 :=
  append_harmonic 335 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 367 32=373631612592 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 111 399, harmonic i)=7323850479724 :=
  append_harmonic 367 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 399 32=310668367534 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 111 431, harmonic i)=7634518847258 :=
  append_harmonic 399 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 431 32=249725906640 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 111 463, harmonic i)=7884244753898 :=
  append_harmonic 431 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 463 32=227231666633 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 111 495, harmonic i)=8111476420531 :=
  append_harmonic 463 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 495 30=203265853043 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 111 525, harmonic i)=8314742273574 :=
  append_harmonic 495 30 harmonicPrefix11 (by decide) part12

theorem harmonic_exact : (∑ i∈Ico 111 525,harmonic i)=8314742273574 :=
  harmonicPrefix12

def spatialLimit (h : ℕ) : ℕ := 88772968569

theorem positive_height {h : ℕ} (first : 1108≤ h) (last : h<1117) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2182/scale:ℕ):ℤ) -
      ((8314742273574+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 447 scale+132682414213 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1108
