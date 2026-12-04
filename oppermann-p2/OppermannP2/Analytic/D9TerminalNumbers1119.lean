import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.Analytic.D9CoarseLevels1119
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff452
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1119. -/

namespace OppermannP2.D9Terminal.H1119

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from OppermannP2.Analytic.D9CoarseLevels1119

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff452.output

private def lowerLane : ℕ := packedLowerTail% physical, 4964
private def topLane : ℕ := packedUpperTail% physical, 7089

def rough (h : ℕ) : ℕ := roughRead lowerLane 4964 h
def top (h : ℕ) : ℕ := topRead topLane 7089 h 2206 531

theorem rough_checked {h : ℕ} (last : h<1129) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1129) :
    (∑ i∈Ico 531 552,markedBitWords (expandQuarter physical) (offset h) 452 2206 i) ≤ top h :=
  top_le (start:=7089) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal452Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint452
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-452 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal452Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 452=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint452

open Lean Elab Term in
elab "terminal452Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper452 : ℕ := terminal452Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 452 2206 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-113]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-113]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper452⟩ 452 2206 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper452 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper452⟩ 452 2206 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 113 start,harmonic i)=a) (room : 113≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 113 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 113 32=1701888932781 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 113 145, harmonic i)=1701888932781 :=
  (harmonicGroup_eq 113 32).trans part0

private theorem part1 : harmonicGroup 145 32=1263279204218 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 113 177, harmonic i)=2965168136999 :=
  append_harmonic 145 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 177 32=978266934886 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 113 209, harmonic i)=3943435071885 :=
  append_harmonic 177 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 209 32=787604170430 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 113 241, harmonic i)=4731039242315 :=
  append_harmonic 209 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 241 32=660148757094 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 113 273, harmonic i)=5391187999409 :=
  append_harmonic 241 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 273 32=581529737479 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 113 305, harmonic i)=5972717736888 :=
  append_harmonic 273 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 305 32=511557242505 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 113 337, harmonic i)=6484274979393 :=
  append_harmonic 305 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 337 32=439368388814 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 113 369, harmonic i)=6923643368207 :=
  append_harmonic 337 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 369 32=373916288309 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 113 401, harmonic i)=7297559656516 :=
  append_harmonic 369 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 401 32=312165850033 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 113 433, harmonic i)=7609725506549 :=
  append_harmonic 401 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 433 32=251299846148 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 113 465, harmonic i)=7861025352697 :=
  append_harmonic 433 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 465 32=225914737729 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 113 497, harmonic i)=8086940090426 :=
  append_harmonic 465 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 497 32=215459738183 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 113 529, harmonic i)=8302399828609 :=
  append_harmonic 497 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 529 2=13070834669 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 113 531, harmonic i)=8315470663278 :=
  append_harmonic 529 2 harmonicPrefix12 (by decide) part13

theorem harmonic_exact : (∑ i∈Ico 113 531,harmonic i)=8315470663278 :=
  harmonicPrefix13

def spatialLimit (h : ℕ) : ℕ := 87583473600

theorem positive_height {h : ℕ} (first : 1119≤ h) (last : h<1129) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2206/scale:ℕ):ℤ) -
      ((8315470663278+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 452 scale+130534479801 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1119
