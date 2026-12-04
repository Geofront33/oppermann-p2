import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.Analytic.D9CoarseLevels752
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff333
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 752. -/

namespace OppermannP2.D9Terminal.H752

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from OppermannP2.Analytic.D9CoarseLevels752

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff333.output

private def lowerLane : ℕ := packedLowerTail% physical, 5700
private def topLane : ℕ := packedUpperTail% physical, 7089

def rough (h : ℕ) : ℕ := roughRead lowerLane 5700 h
def top (h : ℕ) : ℕ := topRead topLane 7089 h 1471 347

theorem rough_checked {h : ℕ} (last : h<761) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<761) :
    (∑ i∈Ico 347 368,markedBitWords (expandQuarter physical) (offset h) 333 1471 i) ≤ top h :=
  top_le (start:=7089) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal333Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint333
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-333 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal333Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 333=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint333

open Lean Elab Term in
elab "terminal333Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper333 : ℕ := terminal333Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 333 1471 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-83]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-83]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper333⟩ 333 1471 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper333 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper333⟩ 333 1471 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 83 start,harmonic i)=a) (room : 83≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 83 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 83 32=2152185032327 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 83 115, harmonic i)=2152185032327 :=
  (harmonicGroup_eq 83 32).trans part0

private theorem part1 : harmonicGroup 115 32=1489703009519 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 83 147, harmonic i)=3641888041846 :=
  append_harmonic 115 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 147 32=1144289307012 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 83 179, harmonic i)=4786177348858 :=
  append_harmonic 147 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 179 32=953224153874 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 83 211, harmonic i)=5739401502732 :=
  append_harmonic 179 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 211 32=775319168139 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 83 243, harmonic i)=6514720670871 :=
  append_harmonic 211 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 243 32=609579751521 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 83 275, harmonic i)=7124300422392 :=
  append_harmonic 243 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 275 32=453719378226 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 83 307, harmonic i)=7578019800618 :=
  append_harmonic 275 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 307 32=368589265002 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 83 339, harmonic i)=7946609065620 :=
  append_harmonic 307 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 339 8=86181714644 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 83 347, harmonic i)=8032790780264 :=
  append_harmonic 339 8 harmonicPrefix7 (by decide) part8

theorem harmonic_exact : (∑ i∈Ico 83 347,harmonic i)=8032790780264 :=
  harmonicPrefix8

def spatialLimit (h : ℕ) : ℕ := 171530836559



#print axioms harmonic_exact

end OppermannP2.D9Terminal.H752
