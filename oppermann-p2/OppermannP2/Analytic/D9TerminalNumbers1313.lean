import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1313
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff530
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1313. -/

namespace OppermannP2.D9Terminal.H1313

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1313

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff530.output

private def lowerLane : ℕ := packedLowerTail% physical, 4586
private def topLane : ℕ := packedUpperTail% physical, 7099

def rough (h : ℕ) : ℕ := roughRead lowerLane 4586 h
def top (h : ℕ) : ℕ := topRead topLane 7099 h 2594 628

theorem rough_checked {h : ℕ} (last : h<1318) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1318) :
    (∑ i∈Ico 628 649,markedBitWords (expandQuarter physical) (offset h) 530 2594 i) ≤ top h :=
  top_le (start:=7099) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal530Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint530
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-530 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal530Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 530=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint530

open Lean Elab Term in
elab "terminal530Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper530 : ℕ := terminal530Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 530 2594 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-132]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-132]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper530⟩ 530 2594 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper530 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper530⟩ 530 2594 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 132 start,harmonic i)=a) (room : 132≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 132 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 132 32=1467467566071 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 132 164, harmonic i)=1467467566071 :=
  (harmonicGroup_eq 132 32).trans part0

private theorem part1 : harmonicGroup 164 32=1152873611535 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 132 196, harmonic i)=2620341177606 :=
  append_harmonic 164 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 196 32=918456487294 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 132 228, harmonic i)=3538797664900 :=
  append_harmonic 196 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 228 32=754967441474 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 132 260, harmonic i)=4293765106374 :=
  append_harmonic 228 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 260 32=638621605671 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 132 292, harmonic i)=4932386712045 :=
  append_harmonic 260 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 292 32=559476620942 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 132 324, harmonic i)=5491863332987 :=
  append_harmonic 292 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 324 32=507220453224 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 132 356, harmonic i)=5999083786211 :=
  append_harmonic 324 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 356 32=457215000904 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 132 388, harmonic i)=6456298787115 :=
  append_harmonic 356 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 388 32=403140247356 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 132 420, harmonic i)=6859439034471 :=
  append_harmonic 388 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 420 32=353875480041 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 132 452, harmonic i)=7213314514512 :=
  append_harmonic 420 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 452 32=312845657269 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 132 484, harmonic i)=7526160171781 :=
  append_harmonic 452 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 484 32=271307719294 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 132 516, harmonic i)=7797467891075 :=
  append_harmonic 484 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 516 32=219388924229 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 132 548, harmonic i)=8016856815304 :=
  append_harmonic 516 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 548 32=202963175161 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 132 580, harmonic i)=8219819990465 :=
  append_harmonic 548 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 580 32=202447420080 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 132 612, harmonic i)=8422267410545 :=
  append_harmonic 580 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 612 16=102139266318 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 132 628, harmonic i)=8524406676863 :=
  append_harmonic 612 16 harmonicPrefix14 (by decide) part15

theorem harmonic_exact : (∑ i∈Ico 132 628,harmonic i)=8524406676863 :=
  harmonicPrefix15

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1313)) 73779986963+496

theorem positive_height {h : ℕ} (first : 1313≤ h) (last : h<1318) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2594/scale:ℕ):ℤ) -
      ((8524406676863+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 530 scale+134050805276 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1313
