import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1494
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff604
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1494. -/

namespace OppermannP2.D9Terminal.H1494

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1494

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff604.output

private def lowerLane : ℕ := packedLowerTail% physical, 4206
private def topLane : ℕ := packedUpperTail% physical, 7079

def rough (h : ℕ) : ℕ := roughRead lowerLane 4206 h
def top (h : ℕ) : ℕ := topRead topLane 7079 h 2956 718

theorem rough_checked {h : ℕ} (last : h<1508) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1508) :
    (∑ i∈Ico 718 739,markedBitWords (expandQuarter physical) (offset h) 604 2956 i) ≤ top h :=
  top_le (start:=7079) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal604Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint604
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-604 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal604Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 604=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint604

open Lean Elab Term in
elab "terminal604Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper604 : ℕ := terminal604Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 604 2956 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-151]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-151]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper604⟩ 604 2956 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper604 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper604⟩ 604 2956 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 151 start,harmonic i)=a) (room : 151≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 151 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 151 32=1325855266164 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 151 183, harmonic i)=1325855266164 :=
  (harmonicGroup_eq 151 32).trans part0

private theorem part1 : harmonicGroup 183 32=1052930795850 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 151 215, harmonic i)=2378786062014 :=
  append_harmonic 183 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 215 32=856769211245 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 151 247, harmonic i)=3235555273259 :=
  append_harmonic 215 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 247 32=714142326337 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 151 279, harmonic i)=3949697599596 :=
  append_harmonic 247 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 279 32=608556797776 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 151 311, harmonic i)=4558254397372 :=
  append_harmonic 279 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 311 32=530437349631 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 151 343, harmonic i)=5088691747003 :=
  append_harmonic 311 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 343 32=475812269043 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 151 375, harmonic i)=5564504016046 :=
  append_harmonic 343 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 375 32=437424839971 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 151 407, harmonic i)=6001928856017 :=
  append_harmonic 375 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 407 32=399078602950 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 151 439, harmonic i)=6401007458967 :=
  append_harmonic 407 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 439 32=356701858950 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 151 471, harmonic i)=6757709317917 :=
  append_harmonic 439 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 471 32=318638378624 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 151 503, harmonic i)=7076347696541 :=
  append_harmonic 471 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 503 32=282771843023 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 151 535, harmonic i)=7359119539564 :=
  append_harmonic 503 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 535 32=258717340015 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 151 567, harmonic i)=7617836879579 :=
  append_harmonic 535 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 567 32=218373237755 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 151 599, harmonic i)=7836210117334 :=
  append_harmonic 567 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 599 32=182881837366 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 151 631, harmonic i)=8019091954700 :=
  append_harmonic 599 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 631 32=174834195742 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 151 663, harmonic i)=8193926150442 :=
  append_harmonic 631 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 663 32=170520768252 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 151 695, harmonic i)=8364446918694 :=
  append_harmonic 663 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 695 23=121254017243 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 151 718, harmonic i)=8485700935937 :=
  append_harmonic 695 23 harmonicPrefix16 (by decide) part17

theorem harmonic_exact : (∑ i∈Ico 151 718,harmonic i)=8485700935937 :=
  harmonicPrefix17

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1494)) 146968447531+567

theorem positive_height {h : ℕ} (first : 1494≤ h) (last : h<1508) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2956/scale:ℕ):ℤ) -
      ((8485700935937+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 604 scale+131127924841 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1494
