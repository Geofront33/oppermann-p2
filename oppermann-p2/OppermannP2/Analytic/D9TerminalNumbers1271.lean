import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1271
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff562
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1271. -/

namespace OppermannP2.D9Terminal.H1271

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1271

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff562.output

private def lowerLane : ℕ := packedLowerTail% physical, 4666
private def topLane : ℕ := packedUpperTail% physical, 7055

def rough (h : ℕ) : ℕ := roughRead lowerLane 4666 h
def top (h : ℕ) : ℕ := topRead topLane 7055 h 2471 597

theorem rough_checked {h : ℕ} (last : h<1278) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1278) :
    (∑ i∈Ico 597 618,markedBitWords (expandQuarter physical) (offset h) 562 2471 i) ≤ top h :=
  top_le (start:=7055) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal562Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint562
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-562 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal562Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 562=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint562

open Lean Elab Term in
elab "terminal562Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper562 : ℕ := terminal562Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 562 2471 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-140]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-140]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper562⟩ 562 2471 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper562 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper562⟩ 562 2471 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 140 start,harmonic i)=a) (room : 140≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 140 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 140 32=1374906689282 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 140 172, harmonic i)=1374906689282 :=
  (harmonicGroup_eq 140 32).trans part0

private theorem part1 : harmonicGroup 172 32=1089863798382 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 140 204, harmonic i)=2464770487664 :=
  append_harmonic 172 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 204 32=883829985143 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 140 236, harmonic i)=3348600472807 :=
  append_harmonic 204 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 236 32=746152978739 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 140 268, harmonic i)=4094753451546 :=
  append_harmonic 236 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 268 32=655728318440 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 140 300, harmonic i)=4750481769986 :=
  append_harmonic 268 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 300 32=590345555203 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 140 332, harmonic i)=5340827325189 :=
  append_harmonic 300 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 332 32=532913974214 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 140 364, harmonic i)=5873741299403 :=
  append_harmonic 332 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 364 32=466897036266 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 140 396, harmonic i)=6340638335669 :=
  append_harmonic 364 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 396 32=406410124763 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 140 428, harmonic i)=6747048460432 :=
  append_harmonic 396 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 428 32=352523591093 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 140 460, harmonic i)=7099572051525 :=
  append_harmonic 428 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 460 32=309105260052 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 140 492, harmonic i)=7408677311577 :=
  append_harmonic 460 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 492 32=244121636781 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 140 524, harmonic i)=7652798948358 :=
  append_harmonic 492 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 524 32=211339996718 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 140 556, harmonic i)=7864138945076 :=
  append_harmonic 524 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 556 32=193671949975 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 140 588, harmonic i)=8057810895051 :=
  append_harmonic 556 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 588 9=48963258977 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 140 597, harmonic i)=8106774154028 :=
  append_harmonic 588 9 harmonicPrefix13 (by decide) part14

theorem harmonic_exact : (∑ i∈Ico 140 597,harmonic i)=8106774154028 :=
  harmonicPrefix14

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1271)) 38837961425+457

theorem positive_height {h : ℕ} (first : 1271≤ h) (last : h<1278) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2471/scale:ℕ):ℤ) -
      ((8106774154028+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 562 scale+32295591709 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1271
