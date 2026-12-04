import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1696
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff685
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1696. -/

namespace OppermannP2.D9Terminal.H1696

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1696

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff685.output

private def lowerLane : ℕ := packedLowerTail% physical, 3790
private def topLane : ℕ := packedUpperTail% physical, 7067

def rough (h : ℕ) : ℕ := roughRead lowerLane 3790 h
def top (h : ℕ) : ℕ := topRead topLane 7067 h 3360 819

theorem rough_checked {h : ℕ} (last : h<1716) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1716) :
    (∑ i∈Ico 819 840,markedBitWords (expandQuarter physical) (offset h) 685 3360 i) ≤ top h :=
  top_le (start:=7067) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal685Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint685
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-685 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal685Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 685=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint685

open Lean Elab Term in
elab "terminal685Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper685 : ℕ := terminal685Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 685 3360 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-171]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-171]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper685⟩ 685 3360 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper685 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper685⟩ 685 3360 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 171 start,harmonic i)=a) (room : 171≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 171 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 171 32=1176655424585 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 171 203, harmonic i)=1176655424585 :=
  (harmonicGroup_eq 171 32).trans part0

private theorem part1 : harmonicGroup 203 32=965829202236 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 171 235, harmonic i)=2142484626821 :=
  append_harmonic 203 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 235 32=801542203037 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 171 267, harmonic i)=2944026829858 :=
  append_harmonic 235 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 267 32=677009393980 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 171 299, harmonic i)=3621036223838 :=
  append_harmonic 267 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 299 32=582335912148 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 171 331, harmonic i)=4203372135986 :=
  append_harmonic 299 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 331 32=508873916553 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 171 363, harmonic i)=4712246052539 :=
  append_harmonic 331 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 363 32=452873563858 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 171 395, harmonic i)=5165119616397 :=
  append_harmonic 363 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 395 32=412182171859 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 171 427, harmonic i)=5577301788256 :=
  append_harmonic 395 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 427 32=382807484435 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 171 459, harmonic i)=5960109272691 :=
  append_harmonic 427 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 459 32=353920577575 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 171 491, harmonic i)=6314029850266 :=
  append_harmonic 459 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 491 32=320998463291 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 171 523, harmonic i)=6635028313557 :=
  append_harmonic 491 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 523 32=290511737145 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 171 555, harmonic i)=6925540050702 :=
  append_harmonic 523 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 555 32=262033054747 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 171 587, harmonic i)=7187573105449 :=
  append_harmonic 555 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 587 32=237737959741 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 171 619, harmonic i)=7425311065190 :=
  append_harmonic 587 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 619 32=219410462336 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 171 651, harmonic i)=7644721527526 :=
  append_harmonic 619 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 651 32=186997199847 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 171 683, harmonic i)=7831718727373 :=
  append_harmonic 651 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 683 32=159179516342 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 171 715, harmonic i)=7990898243715 :=
  append_harmonic 683 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 715 32=152357533633 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 171 747, harmonic i)=8143255777348 :=
  append_harmonic 715 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 747 32=149313519036 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 171 779, harmonic i)=8292569296384 :=
  append_harmonic 747 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 779 32=149895470233 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 171 811, harmonic i)=8442464766617 :=
  append_harmonic 779 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 811 8=38348283351 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 171 819, harmonic i)=8480813049968 :=
  append_harmonic 811 8 harmonicPrefix19 (by decide) part20

theorem harmonic_exact : (∑ i∈Ico 171 819,harmonic i)=8480813049968 :=
  harmonicPrefix20

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1696)) 143175369746+648

theorem positive_height {h : ℕ} (first : 1696≤ h) (last : h<1716) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 3360/scale:ℕ):ℤ) -
      ((8480813049968+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 685 scale+132354032807 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1696
