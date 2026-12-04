import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1883
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff761
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1883. -/

namespace OppermannP2.D9Terminal.H1883

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1883

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff761.output

private def lowerLane : ℕ := packedLowerTail% physical, 3408
private def topLane : ℕ := packedUpperTail% physical, 7045

def rough (h : ℕ) : ℕ := roughRead lowerLane 3408 h
def top (h : ℕ) : ℕ := topRead topLane 7045 h 3718 909

theorem rough_checked {h : ℕ} (last : h<1907) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1907) :
    (∑ i∈Ico 909 930,markedBitWords (expandQuarter physical) (offset h) 761 3718 i) ≤ top h :=
  top_le (start:=7045) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal761Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint761
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-761 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal761Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 761=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint761

open Lean Elab Term in
elab "terminal761Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper761 : ℕ := terminal761Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 761 3718 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-190]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-190]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper761⟩ 761 3718 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper761 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper761⟩ 761 3718 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 190 start,harmonic i)=a) (room : 190≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 190 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 190 32=1068840276387 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 190 222, harmonic i)=1068840276387 :=
  (harmonicGroup_eq 190 32).trans part0

private theorem part1 : harmonicGroup 222 32=893592238576 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 190 254, harmonic i)=1962432514963 :=
  append_harmonic 222 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 254 32=753112112386 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 190 286, harmonic i)=2715544627349 :=
  append_harmonic 254 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 286 32=643304450684 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 190 318, harmonic i)=3358849078033 :=
  append_harmonic 286 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 318 32=558214606834 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 190 350, harmonic i)=3917063684867 :=
  append_harmonic 318 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 350 32=490651161090 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 190 382, harmonic i)=4407714845957 :=
  append_harmonic 350 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 382 32=437026081455 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 190 414, harmonic i)=4844740927412 :=
  append_harmonic 382 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 414 32=395387256925 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 190 446, harmonic i)=5240128184337 :=
  append_harmonic 414 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 446 32=364798430696 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 190 478, harmonic i)=5604926615033 :=
  append_harmonic 446 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 478 32=341411266767 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 190 510, harmonic i)=5946337881800 :=
  append_harmonic 478 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 510 32=318136064095 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 190 542, harmonic i)=6264473945895 :=
  append_harmonic 510 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 542 32=291216110743 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 190 574, harmonic i)=6555690056638 :=
  append_harmonic 542 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 574 32=266115183039 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 190 606, harmonic i)=6821805239677 :=
  append_harmonic 574 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 606 32=242524430231 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 190 638, harmonic i)=7064329669908 :=
  append_harmonic 606 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 638 32=220144472880 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 190 670, harmonic i)=7284474142788 :=
  append_harmonic 638 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 670 32=206001628668 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 190 702, harmonic i)=7490475771456 :=
  append_harmonic 670 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 702 32=184448268116 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 190 734, harmonic i)=7674924039572 :=
  append_harmonic 702 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 734 32=157531843615 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 190 766, harmonic i)=7832455883187 :=
  append_harmonic 734 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 766 32=138090878538 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 190 798, harmonic i)=7970546761725 :=
  append_harmonic 766 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 798 32=133183956816 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 190 830, harmonic i)=8103730718541 :=
  append_harmonic 798 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 830 32=129306236567 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 190 862, harmonic i)=8233036955108 :=
  append_harmonic 830 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 862 32=125749742625 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 190 894, harmonic i)=8358786697733 :=
  append_harmonic 862 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 894 15=56966182031 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 190 909, harmonic i)=8415752879764 :=
  append_harmonic 894 15 harmonicPrefix21 (by decide) part22

theorem harmonic_exact : (∑ i∈Ico 190 909,harmonic i)=8415752879764 :=
  harmonicPrefix22

def spatialLimit (h : ℕ) : ℕ := if h<1895 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 1883≤ h) (last : h<1907) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 3718/scale:ℕ):ℤ) -
      ((8415752879764+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 761 scale+128983264610 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1883
