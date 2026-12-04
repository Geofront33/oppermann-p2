import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1799
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff727
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1799. -/

namespace OppermannP2.D9Terminal.H1799

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1799

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff727.output

private def lowerLane : ℕ := packedLowerTail% physical, 3580
private def topLane : ℕ := packedUpperTail% physical, 7065

def rough (h : ℕ) : ℕ := roughRead lowerLane 3580 h
def top (h : ℕ) : ℕ := topRead topLane 7065 h 3566 871

theorem rough_checked {h : ℕ} (last : h<1821) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1821) :
    (∑ i∈Ico 871 892,markedBitWords (expandQuarter physical) (offset h) 727 3566 i) ≤ top h :=
  top_le (start:=7065) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal727Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint727
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-727 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal727Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 727=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint727

open Lean Elab Term in
elab "terminal727Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper727 : ℕ := terminal727Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 727 3566 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-181]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-181]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper727⟩ 727 3566 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper727 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper727⟩ 727 3566 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 181 start,harmonic i)=a) (room : 181≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 181 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 181 32=1099474490467 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 181 213, harmonic i)=1099474490467 :=
  (harmonicGroup_eq 181 32).trans part0

private theorem part1 : harmonicGroup 213 32=928043072902 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 181 245, harmonic i)=2027517563369 :=
  append_harmonic 213 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 245 32=777009894177 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 181 277, harmonic i)=2804527457546 :=
  append_harmonic 245 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 277 32=660418812566 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 181 309, harmonic i)=3464946270112 :=
  append_harmonic 277 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 309 32=570828909860 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 181 341, harmonic i)=4035775179972 :=
  append_harmonic 309 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 341 32=500591183253 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 181 373, harmonic i)=4536366363225 :=
  append_harmonic 341 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 373 32=445553612225 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 181 405, harmonic i)=4981919975450 :=
  append_harmonic 373 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 405 32=403921038940 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 181 437, harmonic i)=5385841014390 :=
  append_harmonic 405 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 437 32=374129976986 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 181 469, harmonic i)=5759970991376 :=
  append_harmonic 437 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 469 32=349876644120 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 181 501, harmonic i)=6109847635496 :=
  append_harmonic 469 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 501 32=321658601290 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 181 533, harmonic i)=6431506236786 :=
  append_harmonic 501 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 533 32=293126683020 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 181 565, harmonic i)=6724632919806 :=
  append_harmonic 533 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 565 32=266528895498 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 181 597, harmonic i)=6991161815304 :=
  append_harmonic 565 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 597 32=241917779459 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 181 629, harmonic i)=7233079594763 :=
  append_harmonic 597 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 629 32=221915383092 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 181 661, harmonic i)=7454994977855 :=
  append_harmonic 629 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 661 32=204708205287 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 181 693, harmonic i)=7659703183142 :=
  append_harmonic 661 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 693 32=175360573721 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 181 725, harmonic i)=7835063756863 :=
  append_harmonic 693 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 725 32=149711364993 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 181 757, harmonic i)=7984775121856 :=
  append_harmonic 725 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 757 32=143782202853 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 181 789, harmonic i)=8128557324709 :=
  append_harmonic 757 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 789 32=139350172740 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 181 821, harmonic i)=8267907497449 :=
  append_harmonic 789 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 821 32=138490754580 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 181 853, harmonic i)=8406398252029 :=
  append_harmonic 821 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 853 18=80552079013 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 181 871, harmonic i)=8486950331042 :=
  append_harmonic 853 18 harmonicPrefix20 (by decide) part21

theorem harmonic_exact : (∑ i∈Ico 181 871,harmonic i)=8486950331042 :=
  harmonicPrefix21

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1799)) 125601548089+690

theorem positive_height {h : ℕ} (first : 1799≤ h) (last : h<1821) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 3566/scale:ℕ):ℤ) -
      ((8486950331042+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 727 scale+131236659007 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1799
