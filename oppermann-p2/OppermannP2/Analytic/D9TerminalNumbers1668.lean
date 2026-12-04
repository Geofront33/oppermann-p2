import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1668
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff666
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1668. -/

namespace OppermannP2.D9Terminal.H1668

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1668

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff666.output

private def lowerLane : ℕ := packedLowerTail% physical, 3878
private def topLane : ℕ := packedUpperTail% physical, 7059

def rough (h : ℕ) : ℕ := roughRead lowerLane 3878 h
def top (h : ℕ) : ℕ := topRead topLane 7059 h 3264 795

theorem rough_checked {h : ℕ} (last : h<1672) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1672) :
    (∑ i∈Ico 795 816,markedBitWords (expandQuarter physical) (offset h) 666 3264 i) ≤ top h :=
  top_le (start:=7059) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal666Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint666
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-666 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal666Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 666=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint666

open Lean Elab Term in
elab "terminal666Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper666 : ℕ := terminal666Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 666 3264 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-166]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-166]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper666⟩ 666 3264 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper666 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper666⟩ 666 3264 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 166 start,harmonic i)=a) (room : 166≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 166 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 166 32=1196756847525 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 166 198, harmonic i)=1196756847525 :=
  (harmonicGroup_eq 166 32).trans part0

private theorem part1 : harmonicGroup 198 32=985370274285 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 166 230, harmonic i)=2182127121810 :=
  append_harmonic 198 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 230 32=813907460478 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 166 262, harmonic i)=2996034582288 :=
  append_harmonic 230 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 262 32=684285545597 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 166 294, harmonic i)=3680320127885 :=
  append_harmonic 262 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 294 32=585991114226 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 166 326, harmonic i)=4266311242111 :=
  append_harmonic 294 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 326 32=510101948353 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 166 358, harmonic i)=4776413190464 :=
  append_harmonic 326 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 358 32=452080812981 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 166 390, harmonic i)=5228494003445 :=
  append_harmonic 358 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 390 32=409944300816 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 166 422, harmonic i)=5638438304261 :=
  append_harmonic 390 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 422 32=379770509455 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 166 454, harmonic i)=6018208813716 :=
  append_harmonic 422 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 454 32=349236299302 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 166 486, harmonic i)=6367445113018 :=
  append_harmonic 454 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 486 32=315590167450 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 166 518, harmonic i)=6683035280468 :=
  append_harmonic 486 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 518 32=284000688224 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 166 550, harmonic i)=6967035968692 :=
  append_harmonic 518 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 550 32=254515238809 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 166 582, harmonic i)=7221551207501 :=
  append_harmonic 550 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 582 32=230862692386 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 166 614, harmonic i)=7452413899887 :=
  append_harmonic 582 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 614 32=207895755997 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 166 646, harmonic i)=7660309655884 :=
  append_harmonic 614 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 646 32=172620236823 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 166 678, harmonic i)=7832929892707 :=
  append_harmonic 646 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 678 32=148594320322 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 166 710, harmonic i)=7981524213029 :=
  append_harmonic 678 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 710 32=140656215193 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 166 742, harmonic i)=8122180428222 :=
  append_harmonic 710 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 742 32=131524448996 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 166 774, harmonic i)=8253704877218 :=
  append_harmonic 742 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 774 21=76565221983 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 166 795, harmonic i)=8330270099201 :=
  append_harmonic 774 21 harmonicPrefix18 (by decide) part19

theorem harmonic_exact : (∑ i∈Ico 166 795,harmonic i)=8330270099201 :=
  harmonicPrefix19

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1668)) 51715267208+629

theorem positive_height {h : ℕ} (first : 1668≤ h) (last : h<1672) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 3264/scale:ℕ):ℤ) -
      ((8330270099201+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 666 scale+156920325417 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1668
