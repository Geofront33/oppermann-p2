import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9QuarterReadouts
import OppermannP2.Analytic.D9CoarseLevels625Sharp
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff264
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 625. -/

namespace OppermannP2.D9Terminal.H625Sharp

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from OppermannP2.Analytic.D9CoarseLevels625Sharp

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff264.output

private def lowerLane : ℕ := packedLowerTail% physical, 5963
private def topLane : ℕ := packedUpperTail% physical, 7104

def rough (a : ℕ) : ℕ := QuarterReadouts.roughRead lowerLane 5963 a
def top (a : ℕ) : ℕ := QuarterReadouts.topRead topLane 7104 a 1222 285

theorem rough_checked {a : ℕ} (last : a<2515) :
    scale-expandQuarter physical false (scoreOffset a)=rough a :=
  QuarterReadouts.rough_eq (by rfl) (by unfold scoreOffset; omega)

theorem top_checked {a : ℕ} (last : a<2515) :
    (∑ i∈Ico 285 306,markedBitWords (expandQuarter physical) (scoreOffset a) 264 1222 i) ≤ top a :=
  QuarterReadouts.top_le (start:=7104) (by rfl) (by unfold scoreOffset; omega) (by decide)

open Lean Elab Term in
elab "terminal264Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint264
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-264 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal264Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 264=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint264

open Lean Elab Term in
elab "terminal264Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper264 : ℕ := terminal264Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 264 1222 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-66]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-66]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper264⟩ 264 1222 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper264 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper264⟩ 264 1222 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 66 start,harmonic i)=a) (room : 66≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 66 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 66 32=2615565825075 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 66 98, harmonic i)=2615565825075 :=
  (harmonicGroup_eq 66 32).trans part0

private theorem part1 : harmonicGroup 98 32=1664575125106 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 66 130, harmonic i)=4280140950181 :=
  append_harmonic 98 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 130 32=1233023017620 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 66 162, harmonic i)=5513163967801 :=
  append_harmonic 130 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 162 32=983438756572 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 66 194, harmonic i)=6496602724373 :=
  append_harmonic 162 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 194 32=743799657168 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 66 226, harmonic i)=7240402381541 :=
  append_harmonic 194 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 226 32=529557931244 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 66 258, harmonic i)=7769960312785 :=
  append_harmonic 226 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 258 27=369272863328 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 66 285, harmonic i)=8139233176113 :=
  append_harmonic 258 27 harmonicPrefix5 (by decide) part6

theorem harmonic_exact : (∑ i∈Ico 66 285,harmonic i)=8139233176113 :=
  harmonicPrefix6



#print axioms harmonic_exact

end OppermannP2.D9Terminal.H625Sharp
