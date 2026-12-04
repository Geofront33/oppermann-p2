import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.Analytic.D9CoarseLevels906
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff366
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 906. -/

namespace OppermannP2.D9Terminal.H906

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from OppermannP2.Analytic.D9CoarseLevels906

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff366.output

private def lowerLane : ℕ := packedLowerTail% physical, 5400
private def topLane : ℕ := packedUpperTail% physical, 7093

def rough (h : ℕ) : ℕ := roughRead lowerLane 5400 h
def top (h : ℕ) : ℕ := topRead topLane 7093 h 1775 423

theorem rough_checked {h : ℕ} (last : h<911) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<911) :
    (∑ i∈Ico 423 444,markedBitWords (expandQuarter physical) (offset h) 366 1775 i) ≤ top h :=
  top_le (start:=7093) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal366Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint366
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-366 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal366Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 366=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint366

open Lean Elab Term in
elab "terminal366Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper366 : ℕ := terminal366Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 366 1775 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-91]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-91]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper366⟩ 366 1775 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper366 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper366⟩ 366 1775 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 91 start,harmonic i)=a) (room : 91≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 91 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 91 32=2002137761689 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 91 123, harmonic i)=2002137761689 :=
  (harmonicGroup_eq 91 32).trans part0

private theorem part1 : harmonicGroup 123 32=1427143759646 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 91 155, harmonic i)=3429281521335 :=
  append_harmonic 123 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 155 32=1064243185925 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 91 187, harmonic i)=4493524707260 :=
  append_harmonic 155 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 187 32=843079114238 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 91 219, harmonic i)=5336603821498 :=
  append_harmonic 187 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 219 32=717280846793 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 91 251, harmonic i)=6053884668291 :=
  append_harmonic 219 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 251 32=606381027039 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 91 283, harmonic i)=6660265695330 :=
  append_harmonic 251 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 283 32=499438630416 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 91 315, harmonic i)=7159704325746 :=
  append_harmonic 283 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 315 32=402185035134 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 91 347, harmonic i)=7561889360880 :=
  append_harmonic 315 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 347 32=309005403393 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 91 379, harmonic i)=7870894764273 :=
  append_harmonic 347 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 379 32=271685702731 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 91 411, harmonic i)=8142580467004 :=
  append_harmonic 379 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 411 12=95535239737 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 91 423, harmonic i)=8238115706741 :=
  append_harmonic 411 12 harmonicPrefix9 (by decide) part10

theorem harmonic_exact : (∑ i∈Ico 91 423,harmonic i)=8238115706741 :=
  harmonicPrefix10

def spatialLimit (h : ℕ) : ℕ := 99430825295

theorem positive_height {h : ℕ} (first : 906≤ h) (last : h<911) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 1775/scale:ℕ):ℤ) -
      ((8238115706741+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 366 scale+139491831845 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H906
