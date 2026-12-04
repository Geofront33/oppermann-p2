import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1515
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff612
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1515. -/

namespace OppermannP2.D9Terminal.H1515

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1515

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff612.output

private def lowerLane : ℕ := packedLowerTail% physical, 4166
private def topLane : ℕ := packedUpperTail% physical, 7083

def rough (h : ℕ) : ℕ := roughRead lowerLane 4166 h
def top (h : ℕ) : ℕ := topRead topLane 7083 h 2998 729

theorem rough_checked {h : ℕ} (last : h<1528) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1528) :
    (∑ i∈Ico 729 750,markedBitWords (expandQuarter physical) (offset h) 612 2998 i) ≤ top h :=
  top_le (start:=7083) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal612Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint612
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-612 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal612Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 612=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint612

open Lean Elab Term in
elab "terminal612Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper612 : ℕ := terminal612Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 612 2998 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-153]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-153]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper612⟩ 612 2998 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper612 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper612⟩ 612 2998 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 153 start,harmonic i)=a) (room : 153≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 153 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 153 32=1310705018618 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 153 185, harmonic i)=1310705018618 :=
  (harmonicGroup_eq 153 32).trans part0

private theorem part1 : harmonicGroup 185 32=1043735037189 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 153 217, harmonic i)=2354440055807 :=
  append_harmonic 185 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 217 32=851122891789 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 153 249, harmonic i)=3205562947596 :=
  append_harmonic 217 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 249 32=710402068510 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 153 281, harmonic i)=3915965016106 :=
  append_harmonic 249 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 281 32=605949080658 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 153 313, harmonic i)=4521914096764 :=
  append_harmonic 281 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 313 32=528118372090 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 153 345, harmonic i)=5050032468854 :=
  append_harmonic 313 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 345 32=473016855889 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 153 377, harmonic i)=5523049324743 :=
  append_harmonic 345 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 377 32=434710672329 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 153 409, harmonic i)=5957759997072 :=
  append_harmonic 377 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 409 32=398624475863 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 153 441, harmonic i)=6356384472935 :=
  append_harmonic 409 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 441 32=357251765973 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 153 473, harmonic i)=6713636238908 :=
  append_harmonic 441 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 473 32=319512400776 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 153 505, harmonic i)=7033148639684 :=
  append_harmonic 473 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 505 32=284335736188 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 153 537, harmonic i)=7317484375872 :=
  append_harmonic 505 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 537 32=260110753784 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 153 569, harmonic i)=7577595129656 :=
  append_harmonic 537 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 569 32=223817477894 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 153 601, harmonic i)=7801412607550 :=
  append_harmonic 569 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 601 32=185313308094 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 153 633, harmonic i)=7986725915644 :=
  append_harmonic 601 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 633 32=173362580795 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 153 665, harmonic i)=8160088496439 :=
  append_harmonic 633 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 665 32=170591766967 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 153 697, harmonic i)=8330680263406 :=
  append_harmonic 665 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 697 32=172316748797 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 153 729, harmonic i)=8502997012203 :=
  append_harmonic 697 32 harmonicPrefix16 (by decide) part17

theorem harmonic_exact : (∑ i∈Ico 153 729,harmonic i)=8502997012203 :=
  harmonicPrefix17

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1515)) 96386568731+576

theorem positive_height {h : ℕ} (first : 1515≤ h) (last : h<1528) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2998/scale:ℕ):ℤ) -
      ((8502997012203+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 612 scale+132424827934 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1515
