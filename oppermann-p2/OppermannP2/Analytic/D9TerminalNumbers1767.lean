import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1767
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff705
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1767. -/

namespace OppermannP2.D9Terminal.H1767

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1767

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff705.output

private def lowerLane : ℕ := packedLowerTail% physical, 3678
private def topLane : ℕ := packedUpperTail% physical, 7055

def rough (h : ℕ) : ℕ := roughRead lowerLane 3678 h
def top (h : ℕ) : ℕ := topRead topLane 7055 h 3460 844

theorem rough_checked {h : ℕ} (last : h<1772) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1772) :
    (∑ i∈Ico 844 865,markedBitWords (expandQuarter physical) (offset h) 705 3460 i) ≤ top h :=
  top_le (start:=7055) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal705Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint705
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-705 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal705Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 705=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint705

open Lean Elab Term in
elab "terminal705Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper705 : ℕ := terminal705Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 705 3460 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-176]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-176]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper705⟩ 705 3460 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper705 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper705⟩ 705 3460 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 176 start,harmonic i)=a) (room : 176≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 176 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 176 32=1145130513676 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 176 208, harmonic i)=1145130513676 :=
  (harmonicGroup_eq 176 32).trans part0

private theorem part1 : harmonicGroup 208 32=944851369138 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 176 240, harmonic i)=2089981882814 :=
  append_harmonic 208 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 240 32=787408678517 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 176 272, harmonic i)=2877390561331 :=
  append_harmonic 240 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 272 32=666371334618 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 176 304, harmonic i)=3543761895949 :=
  append_harmonic 272 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 304 32=573635930680 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 176 336, harmonic i)=4117397826629 :=
  append_harmonic 304 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 336 32=500573740645 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 176 368, harmonic i)=4617971567274 :=
  append_harmonic 336 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 368 32=443555148194 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 176 400, harmonic i)=5061526715468 :=
  append_harmonic 368 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 400 32=400795096692 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 176 432, harmonic i)=5462321812160 :=
  append_harmonic 400 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 432 32=370101440785 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 176 464, harmonic i)=5832423252945 :=
  append_harmonic 432 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 464 32=344331014782 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 176 496, harmonic i)=6176754267727 :=
  append_harmonic 464 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 496 32=315130606318 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 176 528, harmonic i)=6491884874045 :=
  append_harmonic 496 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 528 32=286142979486 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 176 560, harmonic i)=6778027853531 :=
  append_harmonic 528 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 560 32=258616859808 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 176 592, harmonic i)=7036644713339 :=
  append_harmonic 560 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 592 32=232328341501 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 176 624, harmonic i)=7268973054840 :=
  append_harmonic 592 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 624 32=214487980068 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 176 656, harmonic i)=7483461034908 :=
  append_harmonic 624 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 656 32=191048699223 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 176 688, harmonic i)=7674509734131 :=
  append_harmonic 656 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 688 32=160708732711 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 176 720, harmonic i)=7835218466842 :=
  append_harmonic 688 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 720 32=139866655947 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 176 752, harmonic i)=7975085122789 :=
  append_harmonic 720 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 752 32=132877605412 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 176 784, harmonic i)=8107962728201 :=
  append_harmonic 752 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 784 32=124695029712 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 176 816, harmonic i)=8232657757913 :=
  append_harmonic 784 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 816 28=97730313304 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 176 844, harmonic i)=8330388071217 :=
  append_harmonic 816 28 harmonicPrefix19 (by decide) part20

theorem harmonic_exact : (∑ i∈Ico 176 844,harmonic i)=8330388071217 :=
  harmonicPrefix20

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1767)) 47952684724+668

theorem positive_height {h : ℕ} (first : 1767≤ h) (last : h<1772) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 3460/scale:ℕ):ℤ) -
      ((8330388071217+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 705 scale+157974680451 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1767
