import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1416
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff572
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1416. -/

namespace OppermannP2.D9Terminal.H1416

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1416

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff572.output

private def lowerLane : ℕ := packedLowerTail% physical, 4370
private def topLane : ℕ := packedUpperTail% physical, 7087

def rough (h : ℕ) : ℕ := roughRead lowerLane 4370 h
def top (h : ℕ) : ℕ := topRead topLane 7087 h 2800 679

theorem rough_checked {h : ℕ} (last : h<1426) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1426) :
    (∑ i∈Ico 679 700,markedBitWords (expandQuarter physical) (offset h) 572 2800 i) ≤ top h :=
  top_le (start:=7087) (by rfl) (by unfold offset; omega) (by decide)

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

private theorem part0 : harmonicGroup 143 32=1391061463484 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 143 175, harmonic i)=1391061463484 :=
  (harmonicGroup_eq 143 32).trans part0

private theorem part1 : harmonicGroup 175 32=1092186593762 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 143 207, harmonic i)=2483248057246 :=
  append_harmonic 175 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 207 32=881182967083 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 143 239, harmonic i)=3364431024329 :=
  append_harmonic 207 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 239 32=730842762334 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 143 271, harmonic i)=4095273786663 :=
  append_harmonic 239 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 271 32=620607536157 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 143 303, harmonic i)=4715881322820 :=
  append_harmonic 271 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 303 32=540979500815 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 143 335, harmonic i)=5256860823635 :=
  append_harmonic 303 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 335 32=487299104994 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 143 367, harmonic i)=5744159928629 :=
  append_harmonic 335 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 367 32=447033520784 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 143 399, harmonic i)=6191193449413 :=
  append_harmonic 367 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 399 32=400036120173 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 143 431, harmonic i)=6591229569586 :=
  append_harmonic 399 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 431 32=355009737233 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 143 463, harmonic i)=6946239306819 :=
  append_harmonic 431 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 463 32=313824439331 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 143 495, harmonic i)=7260063746150 :=
  append_harmonic 463 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 495 32=284151499206 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 143 527, harmonic i)=7544215245356 :=
  append_harmonic 495 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 527 32=246683456692 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 143 559, harmonic i)=7790898702048 :=
  append_harmonic 527 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 559 32=201900383636 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 143 591, harmonic i)=7992799085684 :=
  append_harmonic 559 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 591 32=188383328828 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 143 623, harmonic i)=8181182414512 :=
  append_harmonic 591 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 623 32=183752708635 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 143 655, harmonic i)=8364935123147 :=
  append_harmonic 623 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 655 24=139309368973 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 143 679, harmonic i)=8504244492120 :=
  append_harmonic 655 24 harmonicPrefix15 (by decide) part16

theorem harmonic_exact : (∑ i∈Ico 143 679,harmonic i)=8504244492120 :=
  harmonicPrefix16

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1416)) 96295924254+536

theorem positive_height {h : ℕ} (first : 1416≤ h) (last : h<1426) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2800/scale:ℕ):ℤ) -
      ((8504244492120+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 572 scale+132639709337 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1416
