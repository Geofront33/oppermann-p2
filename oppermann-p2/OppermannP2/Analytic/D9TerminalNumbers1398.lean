import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1398
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff565
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1398. -/

namespace OppermannP2.D9Terminal.H1398

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1398

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff565.output

private def lowerLane : ℕ := packedLowerTail% physical, 4408
private def topLane : ℕ := packedUpperTail% physical, 7089

def rough (h : ℕ) : ℕ := roughRead lowerLane 4408 h
def top (h : ℕ) : ℕ := topRead topLane 7089 h 2764 670

theorem rough_checked {h : ℕ} (last : h<1407) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1407) :
    (∑ i∈Ico 670 691,markedBitWords (expandQuarter physical) (offset h) 565 2764 i) ≤ top h :=
  top_le (start:=7089) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal565Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint565
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-565 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal565Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 565=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint565

open Lean Elab Term in
elab "terminal565Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper565 : ℕ := terminal565Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 565 2764 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-141]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-141]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper565⟩ 565 2764 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper565 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper565⟩ 565 2764 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 141 start,harmonic i)=a) (room : 141≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 141 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 141 32=1396377915731 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 141 173, harmonic i)=1396377915731 :=
  (harmonicGroup_eq 141 32).trans part0

private theorem part1 : harmonicGroup 173 32=1103019340000 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 141 205, harmonic i)=2499397255731 :=
  append_harmonic 173 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 205 32=888179639187 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 141 237, harmonic i)=3387576894918 :=
  append_harmonic 205 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 237 32=735682381056 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 141 269, harmonic i)=4123259275974 :=
  append_harmonic 237 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 269 32=624164043480 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 141 301, harmonic i)=4747423319454 :=
  append_harmonic 269 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 301 32=544340875329 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 141 333, harmonic i)=5291764194783 :=
  append_harmonic 301 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 333 32=491485797030 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 141 365, harmonic i)=5783249991813 :=
  append_harmonic 333 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 365 32=449163173080 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 141 397, harmonic i)=6232413164893 :=
  append_harmonic 365 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 397 32=400855484848 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 141 429, harmonic i)=6633268649741 :=
  append_harmonic 397 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 429 32=355238352223 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 141 461, harmonic i)=6988507001964 :=
  append_harmonic 429 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 461 32=313141366831 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 141 493, harmonic i)=7301648368795 :=
  append_harmonic 461 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 493 32=285112478082 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 141 525, harmonic i)=7586760846877 :=
  append_harmonic 493 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 525 32=242323983523 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 141 557, harmonic i)=7829084830400 :=
  append_harmonic 525 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 557 32=200000378548 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 141 589, harmonic i)=8029085208948 :=
  append_harmonic 557 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 589 32=190521089025 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 141 621, harmonic i)=8219606297973 :=
  append_harmonic 589 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 621 32=186817439261 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 141 653, harmonic i)=8406423737234 :=
  append_harmonic 621 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 653 17=100152704429 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 141 670, harmonic i)=8506576441663 :=
  append_harmonic 653 17 harmonicPrefix15 (by decide) part16

theorem harmonic_exact : (∑ i∈Ico 141 670,harmonic i)=8506576441663 :=
  harmonicPrefix16

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1398)) 92808315794+529

theorem positive_height {h : ℕ} (first : 1398≤ h) (last : h<1407) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2764/scale:ℕ):ℤ) -
      ((8506576441663+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 565 scale+131854395489 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1398
