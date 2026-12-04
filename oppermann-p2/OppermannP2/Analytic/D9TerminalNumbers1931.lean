import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1931
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff780
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1931. -/

namespace OppermannP2.D9Terminal.H1931

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1931

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff780.output

private def lowerLane : ℕ := packedLowerTail% physical, 3310
private def topLane : ℕ := packedUpperTail% physical, 7043

def rough (h : ℕ) : ℕ := roughRead lowerLane 3310 h
def top (h : ℕ) : ℕ := topRead topLane 7043 h 3814 933

theorem rough_checked {h : ℕ} (last : h<1956) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1956) :
    (∑ i∈Ico 933 954,markedBitWords (expandQuarter physical) (offset h) 780 3814 i) ≤ top h :=
  top_le (start:=7043) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal780Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint780
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-780 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal780Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 780=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint780

open Lean Elab Term in
elab "terminal780Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper780 : ℕ := terminal780Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 780 3814 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-195]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-195]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper780⟩ 780 3814 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper780 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper780⟩ 780 3814 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 195 start,harmonic i)=a) (room : 195≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 195 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 195 32=1052745801139 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 195 227, harmonic i)=1052745801139 :=
  (harmonicGroup_eq 195 32).trans part0

private theorem part1 : harmonicGroup 227 32=876324173339 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 195 259, harmonic i)=1929069974478 :=
  append_harmonic 227 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 259 32=741294272516 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 195 291, harmonic i)=2670364246994 :=
  append_harmonic 259 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 291 32=635017851975 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 195 323, harmonic i)=3305382098969 :=
  append_harmonic 291 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 323 32=552167233863 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 195 355, harmonic i)=3857549332832 :=
  append_harmonic 323 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 355 32=486135272993 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 195 387, harmonic i)=4343684605825 :=
  append_harmonic 355 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 387 32=433318113870 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 195 419, harmonic i)=4777002719695 :=
  append_harmonic 387 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 419 32=391795969982 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 195 451, harmonic i)=5168798689677 :=
  append_harmonic 419 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 451 32=360599826317 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 195 483, harmonic i)=5529398515994 :=
  append_harmonic 451 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 483 32=337489495567 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 195 515, harmonic i)=5866888011561 :=
  append_harmonic 483 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 515 32=316234222533 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 195 547, harmonic i)=6183122234094 :=
  append_harmonic 515 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 547 32=290850446739 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 195 579, harmonic i)=6473972680833 :=
  append_harmonic 547 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 579 32=266510746046 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 195 611, harmonic i)=6740483426879 :=
  append_harmonic 579 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 611 32=243680754870 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 195 643, harmonic i)=6984164181749 :=
  append_harmonic 611 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 643 32=221970632184 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 195 675, harmonic i)=7206134813933 :=
  append_harmonic 643 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 675 32=204679550134 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 195 707, harmonic i)=7410814364067 :=
  append_harmonic 675 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 707 32=190236471577 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 195 739, harmonic i)=7601050835644 :=
  append_harmonic 707 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 739 32=164735236711 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 195 771, harmonic i)=7765786072355 :=
  append_harmonic 739 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 771 32=140674497855 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 195 803, harmonic i)=7906460570210 :=
  append_harmonic 771 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 803 32=131744056365 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 195 835, harmonic i)=8038204626575 :=
  append_harmonic 803 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 835 32=127702512773 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 195 867, harmonic i)=8165907139348 :=
  append_harmonic 835 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 867 32=124301784411 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 195 899, harmonic i)=8290208923759 :=
  append_harmonic 867 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 899 32=120317888602 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 195 931, harmonic i)=8410526812361 :=
  append_harmonic 899 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 931 2=7318572202 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 195 933, harmonic i)=8417845384563 :=
  append_harmonic 931 2 harmonicPrefix22 (by decide) part23

theorem harmonic_exact : (∑ i∈Ico 195 933,harmonic i)=8417845384563 :=
  harmonicPrefix23

def spatialLimit (h : ℕ) : ℕ := if h<1943 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 1931≤ h) (last : h<1956) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 3814/scale:ℕ):ℤ) -
      ((8417845384563+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 780 scale+129877558602 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1931
