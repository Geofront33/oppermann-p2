import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9QuarterReadouts
import OppermannP2.Analytic.D9CoarseLevels673
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff282
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 673. -/

namespace OppermannP2.D9Terminal.H673

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from OppermannP2.Analytic.D9CoarseLevels673

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff282.output

private def lowerLane : ℕ := packedLowerTail% physical, 5865
private def topLane : ℕ := packedUpperTail% physical, 7102

def rough (a : ℕ) : ℕ := QuarterReadouts.roughRead lowerLane 5865 a
def top (a : ℕ) : ℕ := QuarterReadouts.topRead topLane 7102 a 1320 309

theorem rough_checked {a : ℕ} (last : a<2711) :
    scale-expandQuarter physical false (scoreOffset a)=rough a :=
  QuarterReadouts.rough_eq (by rfl) (by unfold scoreOffset; omega)

theorem top_checked {a : ℕ} (last : a<2711) :
    (∑ i∈Ico 309 330,markedBitWords (expandQuarter physical) (scoreOffset a) 282 1320 i) ≤ top a :=
  QuarterReadouts.top_le (start:=7102) (by rfl) (by unfold scoreOffset; omega) (by decide)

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

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 282 1320 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-70]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-70]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper282⟩ 282 1320 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper282 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper282⟩ 282 1320 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 70 start,harmonic i)=a) (room : 70≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 70 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 70 32=2459329810286 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 70 102, harmonic i)=2459329810286 :=
  (harmonicGroup_eq 70 32).trans part0

private theorem part1 : harmonicGroup 102 32=1624911753222 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 70 134, harmonic i)=4084241563508 :=
  append_harmonic 102 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 134 32=1196844703860 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 70 166, harmonic i)=5281086267368 :=
  append_harmonic 134 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 166 32=973613756141 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 70 198, harmonic i)=6254700023509 :=
  append_harmonic 166 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 198 32=762831384293 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 70 230, harmonic i)=7017531407802 :=
  append_harmonic 198 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 230 32=574822322095 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 70 262, harmonic i)=7592353729897 :=
  append_harmonic 230 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 262 32=427927673781 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 70 294, harmonic i)=8020281403678 :=
  append_harmonic 262 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 294 15=189437862069 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 70 309, harmonic i)=8209719265747 :=
  append_harmonic 294 15 harmonicPrefix6 (by decide) part7

theorem harmonic_exact : (∑ i∈Ico 70 309,harmonic i)=8209719265747 :=
  harmonicPrefix7



#print axioms harmonic_exact

end OppermannP2.D9Terminal.H673
