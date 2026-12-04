import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1435
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff580
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1435. -/

namespace OppermannP2.D9Terminal.H1435

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1435

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff580.output

private def lowerLane : ℕ := packedLowerTail% physical, 4328
private def topLane : ℕ := packedUpperTail% physical, 7085

def rough (h : ℕ) : ℕ := roughRead lowerLane 4328 h
def top (h : ℕ) : ℕ := topRead topLane 7085 h 2838 689

theorem rough_checked {h : ℕ} (last : h<1447) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1447) :
    (∑ i∈Ico 689 710,markedBitWords (expandQuarter physical) (offset h) 580 2838 i) ≤ top h :=
  top_le (start:=7085) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal580Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint580
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-580 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal580Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 580=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint580

open Lean Elab Term in
elab "terminal580Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper580 : ℕ := terminal580Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 580 2838 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-145]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-145]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper580⟩ 580 2838 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper580 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper580⟩ 580 2838 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 145 start,harmonic i)=a) (room : 145≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 145 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 145 32=1374085141472 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 145 177, harmonic i)=1374085141472 :=
  (harmonicGroup_eq 145 32).trans part0

private theorem part1 : harmonicGroup 177 32=1082044880834 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 145 209, harmonic i)=2456130022306 :=
  append_harmonic 177 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 209 32=874629416479 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 145 241, harmonic i)=3330759438785 :=
  append_harmonic 209 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 241 32=725780715224 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 145 273, harmonic i)=4056540154009 :=
  append_harmonic 241 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 273 32=616532511156 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 145 305, harmonic i)=4673072665165 :=
  append_harmonic 273 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 305 32=537312985743 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 145 337, harmonic i)=5210385650908 :=
  append_harmonic 305 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 337 32=483432905811 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 145 369, harmonic i)=5693818556719 :=
  append_harmonic 337 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 369 32=444023747119 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 145 401, harmonic i)=6137842303838 :=
  append_harmonic 369 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 401 32=399830577157 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 145 433, harmonic i)=6537672880995 :=
  append_harmonic 401 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 433 32=355672425598 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 145 465, harmonic i)=6893345306593 :=
  append_harmonic 433 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 465 32=315141666046 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 145 497, harmonic i)=7208486972639 :=
  append_harmonic 465 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 497 32=282955029877 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 145 529, harmonic i)=7491442002516 :=
  append_harmonic 497 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 529 32=251395650030 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 145 561, harmonic i)=7742837652546 :=
  append_harmonic 529 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 561 32=205251223262 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 145 593, harmonic i)=7948088875808 :=
  append_harmonic 561 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 593 32=183789130276 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 145 625, harmonic i)=8131878006084 :=
  append_harmonic 593 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 625 32=179361692893 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 145 657, harmonic i)=8311239698977 :=
  append_harmonic 625 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 657 32=182693498092 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 145 689, harmonic i)=8493933197069 :=
  append_harmonic 657 32 harmonicPrefix15 (by decide) part16

theorem harmonic_exact : (∑ i∈Ico 145 689,harmonic i)=8493933197069 :=
  harmonicPrefix16

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1435)) 125276115362+544

theorem positive_height {h : ℕ} (first : 1435≤ h) (last : h<1447) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2838/scale:ℕ):ℤ) -
      ((8493933197069+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 580 scale+131715497441 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1435
