import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1426
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff572
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1426. -/

namespace OppermannP2.D9Terminal.H1426

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1426

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff572.output

private def lowerLane : ℕ := packedLowerTail% physical, 4352
private def topLane : ℕ := packedUpperTail% physical, 7069

def rough (h : ℕ) : ℕ := roughRead lowerLane 4352 h
def top (h : ℕ) : ℕ := topRead topLane 7069 h 2800 679

theorem rough_checked {h : ℕ} (last : h<1435) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1435) :
    (∑ i∈Ico 679 700,markedBitWords (expandQuarter physical) (offset h) 572 2800 i) ≤ top h :=
  top_le (start:=7069) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal572Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint572
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-572 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal572Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 572=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint572

open Lean Elab Term in
elab "terminal572Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper572 : ℕ := terminal572Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 572 2800 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-143]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-143]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper572⟩ 572 2800 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper572 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper572⟩ 572 2800 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 143 start,harmonic i)=a) (room : 143≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 143 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 143 32=1389730510658 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 143 175, harmonic i)=1389730510658 :=
  (harmonicGroup_eq 143 32).trans part0

private theorem part1 : harmonicGroup 175 32=1090874889670 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 143 207, harmonic i)=2480605400328 :=
  append_harmonic 175 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 207 32=879645572038 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 143 239, harmonic i)=3360250972366 :=
  append_harmonic 207 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 239 32=728437036978 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 143 271, harmonic i)=4088688009344 :=
  append_harmonic 239 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 271 32=616847737358 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 143 303, harmonic i)=4705535746702 :=
  append_harmonic 271 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 303 32=535788510658 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 143 335, harmonic i)=5241324257360 :=
  append_harmonic 303 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 335 32=480197270871 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 143 367, harmonic i)=5721521528231 :=
  append_harmonic 335 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 367 32=440008815942 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 143 399, harmonic i)=6161530344173 :=
  append_harmonic 367 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 399 32=394161277184 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 143 431, harmonic i)=6555691621357 :=
  append_harmonic 399 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 431 32=349893745765 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 143 463, harmonic i)=6905585367122 :=
  append_harmonic 431 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 463 32=308868964469 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 143 495, harmonic i)=7214454331591 :=
  append_harmonic 463 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 495 32=276756322082 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 143 527, harmonic i)=7491210653673 :=
  append_harmonic 495 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 527 32=242909106345 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 143 559, harmonic i)=7734119760018 :=
  append_harmonic 527 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 559 32=196973767801 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 143 591, harmonic i)=7931093527819 :=
  append_harmonic 559 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 591 32=177919915026 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 143 623, harmonic i)=8109013442845 :=
  append_harmonic 591 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 623 32=168276747840 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 143 655, harmonic i)=8277290190685 :=
  append_harmonic 623 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 655 24=118145302889 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 143 679, harmonic i)=8395435493574 :=
  append_harmonic 655 24 harmonicPrefix15 (by decide) part16

theorem harmonic_exact : (∑ i∈Ico 143 679,harmonic i)=8395435493574 :=
  harmonicPrefix16

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1426)) 88712224361+536

theorem positive_height {h : ℕ} (first : 1426≤ h) (last : h<1435) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2800/scale:ℕ):ℤ) -
      ((8395435493574+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 572 scale+147217537318 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1426
