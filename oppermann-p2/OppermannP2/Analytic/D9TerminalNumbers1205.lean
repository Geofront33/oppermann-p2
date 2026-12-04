import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1205
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff526
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1205. -/

namespace OppermannP2.D9Terminal.H1205

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1205

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff526.output

private def lowerLane : ℕ := packedLowerTail% physical, 4804
private def topLane : ℕ := packedUpperTail% physical, 7065

def rough (h : ℕ) : ℕ := roughRead lowerLane 4804 h
def top (h : ℕ) : ℕ := topRead topLane 7065 h 2344 565

theorem rough_checked {h : ℕ} (last : h<1209) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1209) :
    (∑ i∈Ico 565 586,markedBitWords (expandQuarter physical) (offset h) 526 2344 i) ≤ top h :=
  top_le (start:=7065) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal526Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint526
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-526 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal526Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 526=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint526

open Lean Elab Term in
elab "terminal526Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper526 : ℕ := terminal526Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 526 2344 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-131]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-131]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper526⟩ 526 2344 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper526 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper526⟩ 526 2344 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 131 start,harmonic i)=a) (room : 131≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 131 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 131 32=1458220538326 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 131 163, harmonic i)=1458220538326 :=
  (harmonicGroup_eq 131 32).trans part0

private theorem part1 : harmonicGroup 163 32=1139903726690 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 131 195, harmonic i)=2598124265016 :=
  append_harmonic 163 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 195 32=914336960275 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 131 227, harmonic i)=3512461225291 :=
  append_harmonic 195 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 227 32=766494622346 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 131 259, harmonic i)=4278955847637 :=
  append_harmonic 227 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 259 32=671438183396 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 131 291, harmonic i)=4950394031033 :=
  append_harmonic 259 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 291 32=602054174633 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 131 323, harmonic i)=5552448205666 :=
  append_harmonic 291 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 323 32=537404646780 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 131 355, harmonic i)=6089852852446 :=
  append_harmonic 323 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 355 32=466379167854 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 131 387, harmonic i)=6556232020300 :=
  append_harmonic 355 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 387 32=401935003740 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 131 419, harmonic i)=6958167024040 :=
  append_harmonic 387 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 419 32=350230002427 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 131 451, harmonic i)=7308397026467 :=
  append_harmonic 419 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 451 32=287531118763 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 131 483, harmonic i)=7595928145230 :=
  append_harmonic 451 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 483 32=231775196051 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 131 515, harmonic i)=7827703341281 :=
  append_harmonic 483 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 515 32=212868873690 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 131 547, harmonic i)=8040572214971 :=
  append_harmonic 515 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 547 18=109266900021 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 131 565, harmonic i)=8149839114992 :=
  append_harmonic 547 18 harmonicPrefix12 (by decide) part13

theorem harmonic_exact : (∑ i∈Ico 131 565,harmonic i)=8149839114992 :=
  harmonicPrefix13

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1205)) 40447870526+434

theorem positive_height {h : ℕ} (first : 1205≤ h) (last : h<1209) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2344/scale:ℕ):ℤ) -
      ((8149839114992+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 526 scale+42337129049 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1205
