import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput2009
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff812
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 2009. -/

namespace OppermannP2.D9Terminal.H2009

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput2009

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff812.output

private def lowerLane : ℕ := packedLowerTail% physical, 3150
private def topLane : ℕ := packedUpperTail% physical, 7039

def rough (h : ℕ) : ℕ := roughRead lowerLane 3150 h
def top (h : ℕ) : ℕ := topRead topLane 7039 h 3970 972

theorem rough_checked {h : ℕ} (last : h<2036) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<2036) :
    (∑ i∈Ico 972 993,markedBitWords (expandQuarter physical) (offset h) 812 3970 i) ≤ top h :=
  top_le (start:=7039) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal812Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint812
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-812 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal812Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 812=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint812

open Lean Elab Term in
elab "terminal812Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper812 : ℕ := terminal812Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 812 3970 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-203]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-203]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper812⟩ 812 3970 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper812 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper812⟩ 812 3970 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 203 start,harmonic i)=a) (room : 203≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 203 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 203 32=1014904847809 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 203 235, harmonic i)=1014904847809 :=
  (harmonicGroup_eq 203 32).trans part0

private theorem part1 : harmonicGroup 235 32=850337637896 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 203 267, harmonic i)=1865242485705 :=
  append_harmonic 235 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 267 32=723326143868 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 203 299, harmonic i)=2588568629573 :=
  append_harmonic 267 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 299 32=622502829785 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 203 331, harmonic i)=3211071459358 :=
  append_harmonic 299 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 331 32=543042333780 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 203 363, harmonic i)=3754113793138 :=
  append_harmonic 331 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 363 32=479407716636 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 203 395, harmonic i)=4233521509774 :=
  append_harmonic 363 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 395 32=427990242188 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 203 427, harmonic i)=4661511751962 :=
  append_harmonic 395 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 427 32=386924972933 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 203 459, harmonic i)=5048436724895 :=
  append_harmonic 427 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 459 32=355161237427 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 203 491, harmonic i)=5403597962322 :=
  append_harmonic 459 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 491 32=331728823007 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 203 523, harmonic i)=5735326785329 :=
  append_harmonic 491 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 523 32=312465543924 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 203 555, harmonic i)=6047792329253 :=
  append_harmonic 523 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 555 32=290372586430 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 203 587, harmonic i)=6338164915683 :=
  append_harmonic 555 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 587 32=267147184361 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 203 619, harmonic i)=6605312100044 :=
  append_harmonic 587 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 619 32=245394236737 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 203 651, harmonic i)=6850706336781 :=
  append_harmonic 619 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 651 32=224845413570 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 203 683, harmonic i)=7075551750351 :=
  append_harmonic 651 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 683 32=205284379434 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 203 715, harmonic i)=7280836129785 :=
  append_harmonic 683 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 715 32=193066243316 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 203 747, harmonic i)=7473902373101 :=
  append_harmonic 715 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 747 32=175131213108 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 203 779, harmonic i)=7649033586209 :=
  append_harmonic 747 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 779 32=151511896588 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 203 811, harmonic i)=7800545482797 :=
  append_harmonic 779 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 811 32=131408534236 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 203 843, harmonic i)=7931954017033 :=
  append_harmonic 811 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 843 32=125670431183 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 203 875, harmonic i)=8057624448216 :=
  append_harmonic 843 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 875 32=122093498463 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 203 907, harmonic i)=8179717946679 :=
  append_harmonic 875 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 907 32=118960148790 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 203 939, harmonic i)=8298678095469 :=
  append_harmonic 907 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 939 32=115429714723 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 203 971, harmonic i)=8414107810192 :=
  append_harmonic 939 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 971 1=3557863843 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 203 972, harmonic i)=8417665674035 :=
  append_harmonic 971 1 harmonicPrefix23 (by decide) part24

theorem harmonic_exact : (∑ i∈Ico 203 972,harmonic i)=8417665674035 :=
  harmonicPrefix24

def spatialLimit (h : ℕ) : ℕ := if h<2021 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 2009≤ h) (last : h<2036) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 3970/scale:ℕ):ℤ) -
      ((8417665674035+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 812 scale+128863451180 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H2009
