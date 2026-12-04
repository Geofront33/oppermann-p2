import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.Analytic.D9CoarseLevels861
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff341
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 861. -/

namespace OppermannP2.D9Terminal.H861

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from OppermannP2.Analytic.D9CoarseLevels861

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff341.output

private def lowerLane : ℕ := packedLowerTail% physical, 5496
private def topLane : ℕ := packedUpperTail% physical, 7109

def rough (h : ℕ) : ℕ := roughRead lowerLane 5496 h
def top (h : ℕ) : ℕ := topRead topLane 7109 h 1694 403

theorem rough_checked {h : ℕ} (last : h<863) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<863) :
    (∑ i∈Ico 403 424,markedBitWords (expandQuarter physical) (offset h) 341 1694 i) ≤ top h :=
  top_le (start:=7109) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal341H861Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint341
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-341 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal341H861Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 341=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint341

open Lean Elab Term in
elab "terminal341H861Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper341 : ℕ := terminal341H861Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 341 1694 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-85]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-85]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper341⟩ 341 1694 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper341 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper341⟩ 341 1694 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 85 start,harmonic i)=a) (room : 85≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 85 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 85 32=2146555243947 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 85 117, harmonic i)=2146555243947 :=
  (harmonicGroup_eq 85 32).trans part0

private theorem part1 : harmonicGroup 117 32=1486684482539 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 85 149, harmonic i)=3633239726486 :=
  append_harmonic 117 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 149 32=1093144094627 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 85 181, harmonic i)=4726383821113 :=
  append_harmonic 149 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 181 32=857822451581 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 85 213, harmonic i)=5584206272694 :=
  append_harmonic 181 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 213 32=725762908086 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 85 245, harmonic i)=6309969180780 :=
  append_harmonic 213 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 245 32=604295124041 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 85 277, harmonic i)=6914264304821 :=
  append_harmonic 245 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 277 32=491942201353 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 85 309, harmonic i)=7406206506174 :=
  append_harmonic 277 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 309 32=388182294289 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 85 341, harmonic i)=7794388800463 :=
  append_harmonic 309 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 341 32=304334416225 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 85 373, harmonic i)=8098723216688 :=
  append_harmonic 341 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 373 30=266369849478 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 85 403, harmonic i)=8365093066166 :=
  append_harmonic 373 30 harmonicPrefix8 (by decide) part9

theorem harmonic_exact : (∑ i∈Ico 85 403,harmonic i)=8365093066166 :=
  harmonicPrefix9

def spatialLimit (h : ℕ) : ℕ := 127825596522



#print axioms harmonic_exact

end OppermannP2.D9Terminal.H861
