import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1721
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff695
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1721. -/

namespace OppermannP2.D9Terminal.H1721

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1721

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff695.output

private def lowerLane : ℕ := packedLowerTail% physical, 3738
private def topLane : ℕ := packedUpperTail% physical, 7067

def rough (h : ℕ) : ℕ := roughRead lowerLane 3738 h
def top (h : ℕ) : ℕ := topRead topLane 7067 h 3410 832

theorem rough_checked {h : ℕ} (last : h<1742) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1742) :
    (∑ i∈Ico 832 853,markedBitWords (expandQuarter physical) (offset h) 695 3410 i) ≤ top h :=
  top_le (start:=7067) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal695Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint695
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-695 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal695Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 695=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint695

open Lean Elab Term in
elab "terminal695Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper695 : ℕ := terminal695Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 695 3410 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-173]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-173]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper695⟩ 695 3410 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper695 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper695⟩ 695 3410 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 173 start,harmonic i)=a) (room : 173≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 173 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 173 32=1145030974702 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 173 205, harmonic i)=1145030974702 :=
  (harmonicGroup_eq 173 32).trans part0

private theorem part1 : harmonicGroup 205 32=958824882584 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 173 237, harmonic i)=2103855857286 :=
  append_harmonic 205 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 237 32=797321987299 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 173 269, harmonic i)=2901177844585 :=
  append_harmonic 237 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 269 32=674310659804 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 173 301, harmonic i)=3575488504389 :=
  append_harmonic 269 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 301 32=580619805592 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 173 333, harmonic i)=4156108309981 :=
  append_harmonic 301 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 333 32=507648054808 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 173 365, harmonic i)=4663756364789 :=
  append_harmonic 333 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 365 32=451596252469 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 173 397, harmonic i)=5115352617258 :=
  append_harmonic 365 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 397 32=410462242039 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 173 429, harmonic i)=5525814859297 :=
  append_harmonic 397 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 429 32=380918805209 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 173 461, harmonic i)=5906733664506 :=
  append_harmonic 429 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 461 32=353688362327 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 173 493, harmonic i)=6260422026833 :=
  append_harmonic 461 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 493 32=321644763707 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 173 525, harmonic i)=6582066790540 :=
  append_harmonic 493 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 525 32=291645264389 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 173 557, harmonic i)=6873712054929 :=
  append_harmonic 525 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 557 32=263696463925 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 173 589, harmonic i)=7137408518854 :=
  append_harmonic 557 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 589 32=238180560371 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 173 621, harmonic i)=7375589079225 :=
  append_harmonic 589 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 621 32=222028933437 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 173 653, harmonic i)=7597618012662 :=
  append_harmonic 621 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 653 32=192106885181 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 173 685, harmonic i)=7789724897843 :=
  append_harmonic 653 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 685 32=161836243558 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 173 717, harmonic i)=7951561141401 :=
  append_harmonic 685 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 717 32=151269242057 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 173 749, harmonic i)=8102830383458 :=
  append_harmonic 717 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 749 32=148006588680 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 173 781, harmonic i)=8250836972138 :=
  append_harmonic 749 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 781 32=147221811307 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 173 813, harmonic i)=8398058783445 :=
  append_harmonic 781 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 813 19=88921014033 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 173 832, harmonic i)=8486979797478 :=
  append_harmonic 813 19 harmonicPrefix19 (by decide) part20

theorem harmonic_exact : (∑ i∈Ico 173 832,harmonic i)=8486979797478 :=
  harmonicPrefix20

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1721)) 126474945589+659

theorem positive_height {h : ℕ} (first : 1721≤ h) (last : h<1742) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 3410/scale:ℕ):ℤ) -
      ((8486979797478+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 695 scale+132473923300 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1721
