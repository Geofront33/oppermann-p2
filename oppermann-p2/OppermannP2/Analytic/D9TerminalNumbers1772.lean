import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1772
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff716
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1772. -/

namespace OppermannP2.D9Terminal.H1772

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1772

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff716.output

private def lowerLane : ℕ := packedLowerTail% physical, 3634
private def topLane : ℕ := packedUpperTail% physical, 7063

def rough (h : ℕ) : ℕ := roughRead lowerLane 3634 h
def top (h : ℕ) : ℕ := topRead topLane 7063 h 3512 857

theorem rough_checked {h : ℕ} (last : h<1794) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1794) :
    (∑ i∈Ico 857 878,markedBitWords (expandQuarter physical) (offset h) 716 3512 i) ≤ top h :=
  top_le (start:=7063) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal716Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint716
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-716 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal716Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 716=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint716

open Lean Elab Term in
elab "terminal716Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper716 : ℕ := terminal716Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 716 3512 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-179]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-179]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper716⟩ 716 3512 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper716 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper716⟩ 716 3512 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 179 start,harmonic i)=a) (room : 179≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 179 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 179 32=1138805057883 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 179 211, harmonic i)=1138805057883 :=
  (harmonicGroup_eq 179 32).trans part0

private theorem part1 : harmonicGroup 211 32=934269011282 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 179 243, harmonic i)=2073074069165 :=
  append_harmonic 211 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 243 32=780703315712 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 179 275, harmonic i)=2853777384877 :=
  append_harmonic 243 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 275 32=662740033813 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 179 307, harmonic i)=3516517418690 :=
  append_harmonic 275 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 307 32=572393283218 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 179 339, harmonic i)=4088910701908 :=
  append_harmonic 307 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 339 32=501534481149 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 179 371, harmonic i)=4590445183057 :=
  append_harmonic 339 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 371 32=446562105473 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 179 403, harmonic i)=5037007288530 :=
  append_harmonic 371 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 403 32=405369966649 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 179 435, harmonic i)=5442377255179 :=
  append_harmonic 403 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 435 32=375922400575 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 179 467, harmonic i)=5818299655754 :=
  append_harmonic 435 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 467 32=350867552701 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 179 499, harmonic i)=6169167208455 :=
  append_harmonic 467 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 499 32=320979250510 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 179 531, harmonic i)=6490146458965 :=
  append_harmonic 499 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 531 32=292188515642 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 179 563, harmonic i)=6782334974607 :=
  append_harmonic 531 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 563 32=265337126329 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 179 595, harmonic i)=7047672100936 :=
  append_harmonic 563 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 595 32=239797179918 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 179 627, harmonic i)=7287469280854 :=
  append_harmonic 595 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 627 32=222510646517 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 179 659, harmonic i)=7509979927371 :=
  append_harmonic 627 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 659 32=199959222837 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 179 691, harmonic i)=7709939150208 :=
  append_harmonic 659 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 691 32=169861848617 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 179 723, harmonic i)=7879800998825 :=
  append_harmonic 691 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 723 32=148955819056 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 179 755, harmonic i)=8028756817881 :=
  append_harmonic 723 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 755 32=144802532890 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 179 787, harmonic i)=8173559350771 :=
  append_harmonic 755 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 787 32=142401996941 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 179 819, harmonic i)=8315961347712 :=
  append_harmonic 787 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 819 32=142113777801 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 179 851, harmonic i)=8458075125513 :=
  append_harmonic 819 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 851 6=26972978233 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 179 857, harmonic i)=8485048103746 :=
  append_harmonic 851 6 harmonicPrefix20 (by decide) part21

theorem harmonic_exact : (∑ i∈Ico 179 857,harmonic i)=8485048103746 :=
  harmonicPrefix21

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1772)) 120007115846+678

theorem positive_height {h : ℕ} (first : 1772≤ h) (last : h<1794) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 3512/scale:ℕ):ℤ) -
      ((8485048103746+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 716 scale+131588323802 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1772
