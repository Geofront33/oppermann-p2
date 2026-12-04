import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.Analytic.D9CoarseLevels882
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff341
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 882. -/

namespace OppermannP2.D9Terminal.H882

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from OppermannP2.Analytic.D9CoarseLevels882

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff341.output

private def lowerLane : ℕ := packedLowerTail% physical, 5456
private def topLane : ℕ := packedUpperTail% physical, 7113

def rough (h : ℕ) : ℕ := roughRead lowerLane 5456 h
def top (h : ℕ) : ℕ := topRead topLane 7113 h 1738 414

theorem rough_checked {h : ℕ} (last : h<883) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<883) :
    (∑ i∈Ico 414 435,markedBitWords (expandQuarter physical) (offset h) 341 1738 i) ≤ top h :=
  top_le (start:=7113) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal341H882Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint341
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-341 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal341H882Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 341=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint341

open Lean Elab Term in
elab "terminal341H882Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper341 : ℕ := terminal341H882Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 341 1738 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-85]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-85]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper341⟩ 341 1738 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper341 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper341⟩ 341 1738 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 85 start,harmonic i)=a) (room : 85≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 85 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 85 32=2157695556245 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 85 117, harmonic i)=2157695556245 :=
  (harmonicGroup_eq 85 32).trans part0

private theorem part1 : harmonicGroup 117 32=1496670023541 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 85 149, harmonic i)=3654365579786 :=
  append_harmonic 117 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 149 32=1096750140331 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 85 181, harmonic i)=4751115720117 :=
  append_harmonic 149 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 181 32=850363191609 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 85 213, harmonic i)=5601478911726 :=
  append_harmonic 181 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 213 32=708928895366 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 85 245, harmonic i)=6310407807092 :=
  append_harmonic 213 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 245 32=595844389184 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 85 277, harmonic i)=6906252196276 :=
  append_harmonic 245 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 277 32=490845701202 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 85 309, harmonic i)=7397097897478 :=
  append_harmonic 277 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 309 32=393236951027 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 85 341, harmonic i)=7790334848505 :=
  append_harmonic 309 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 341 32=303251603603 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 85 373, harmonic i)=8093586452108 :=
  append_harmonic 341 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 373 32=275862978710 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 85 405, harmonic i)=8369449430818 :=
  append_harmonic 373 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 405 9=75373051411 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 85 414, harmonic i)=8444822482229 :=
  append_harmonic 405 9 harmonicPrefix9 (by decide) part10

theorem harmonic_exact : (∑ i∈Ico 85 414,harmonic i)=8444822482229 :=
  harmonicPrefix10

def spatialLimit (h : ℕ) : ℕ := 150389723484



#print axioms harmonic_exact

end OppermannP2.D9Terminal.H882
