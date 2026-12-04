import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9QuarterReadouts
import OppermannP2.Analytic.D9CoarseLevels730
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff282
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 730. -/

namespace OppermannP2.D9Terminal.H730

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from OppermannP2.Analytic.D9CoarseLevels730

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff282.output

private def lowerLane : ℕ := packedLowerTail% physical, 5748
private def topLane : ℕ := packedUpperTail% physical, 7105

def rough (a : ℕ) : ℕ := QuarterReadouts.roughRead lowerLane 5748 a
def top (a : ℕ) : ℕ := QuarterReadouts.topRead topLane 7105 a 1438 339

theorem rough_checked {a : ℕ} (last : a<2946) :
    scale-expandQuarter physical false (scoreOffset a)=rough a :=
  QuarterReadouts.rough_eq (by rfl) (by unfold scoreOffset; omega)

theorem top_checked {a : ℕ} (last : a<2946) :
    (∑ i∈Ico 339 360,markedBitWords (expandQuarter physical) (scoreOffset a) 282 1438 i) ≤ top a :=
  QuarterReadouts.top_le (start:=7105) (by rfl) (by unfold scoreOffset; omega) (by decide)

open Lean Elab Term in
elab "terminal282Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint282
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-282 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal282Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 282=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint282

open Lean Elab Term in
elab "terminal282Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper282 : ℕ := terminal282Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 282 1438 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-70]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-70]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper282⟩ 282 1438 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper282 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper282⟩ 282 1438 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 70 start,harmonic i)=a) (room : 70≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 70 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 70 32=2498279630155 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 70 102, harmonic i)=2498279630155 :=
  (harmonicGroup_eq 70 32).trans part0

private theorem part1 : harmonicGroup 102 32=1644776456118 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 70 134, harmonic i)=4143056086273 :=
  append_harmonic 102 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 134 32=1163200517431 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 70 166, harmonic i)=5306256603704 :=
  append_harmonic 134 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 166 32=905601396062 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 70 198, harmonic i)=6211857999766 :=
  append_harmonic 166 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 198 32=739667513863 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 70 230, harmonic i)=6951525513629 :=
  append_harmonic 198 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 230 32=583362847113 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 70 262, harmonic i)=7534888360742 :=
  append_harmonic 230 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 262 32=439520725580 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 70 294, harmonic i)=7974409086322 :=
  append_harmonic 262 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 294 32=354525452255 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 70 326, harmonic i)=8328934538577 :=
  append_harmonic 294 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 326 13=140569828062 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 70 339, harmonic i)=8469504366639 :=
  append_harmonic 326 13 harmonicPrefix7 (by decide) part8

theorem harmonic_exact : (∑ i∈Ico 70 339,harmonic i)=8469504366639 :=
  harmonicPrefix8



#print axioms harmonic_exact

end OppermannP2.D9Terminal.H730
