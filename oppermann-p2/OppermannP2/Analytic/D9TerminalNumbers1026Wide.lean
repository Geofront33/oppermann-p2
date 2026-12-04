import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.Analytic.D9CoarseLevels1026Wide
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff374
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1026. -/

namespace OppermannP2.D9Terminal.H1026Wide

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from OppermannP2.Analytic.D9CoarseLevels1026Wide

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff374.output

private def lowerLane : ℕ := packedLowerTail% physical, 5168
private def topLane : ℕ := packedUpperTail% physical, 7113

def rough (h : ℕ) : ℕ := roughRead lowerLane 5168 h
def top (h : ℕ) : ℕ := topRead topLane 7113 h 2026 486

theorem rough_checked {h : ℕ} (last : h<1027) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1027) :
    (∑ i∈Ico 486 507,markedBitWords (expandQuarter physical) (offset h) 374 2026 i) ≤ top h :=
  top_le (start:=7113) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal374H1026WideSnapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint374
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-374 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal374H1026WideSnapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 374=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint374

open Lean Elab Term in
elab "terminal374H1026WideUpper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper374 : ℕ := terminal374H1026WideUpper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 374 2026 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-93]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-93]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper374⟩ 374 2026 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper374 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper374⟩ 374 2026 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 93 start,harmonic i)=a) (room : 93≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 93 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 93 32=2013375600234 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 93 125, harmonic i)=2013375600234 :=
  (harmonicGroup_eq 93 32).trans part0

private theorem part1 : harmonicGroup 125 32=1456276350118 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 93 157, harmonic i)=3469651950352 :=
  append_harmonic 125 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 157 32=1086661331312 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 93 189, harmonic i)=4556313281664 :=
  append_harmonic 157 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 189 32=841536199412 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 93 221, harmonic i)=5397849481076 :=
  append_harmonic 189 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 221 32=675068270421 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 93 253, harmonic i)=6072917751497 :=
  append_harmonic 221 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 253 32=568457392398 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 93 285, harmonic i)=6641375143895 :=
  append_harmonic 253 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 285 32=489861929232 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 93 317, harmonic i)=7131237073127 :=
  append_harmonic 285 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 317 32=414750137001 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 93 349, harmonic i)=7545987210128 :=
  append_harmonic 317 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 349 32=346131835240 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 93 381, harmonic i)=7892119045368 :=
  append_harmonic 349 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 381 32=279759452062 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 93 413, harmonic i)=8171878497430 :=
  append_harmonic 381 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 413 32=230655820793 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 93 445, harmonic i)=8402534318223 :=
  append_harmonic 413 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 445 32=218914821782 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 93 477, harmonic i)=8621449140005 :=
  append_harmonic 445 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 477 9=60116038696 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 93 486, harmonic i)=8681565178701 :=
  append_harmonic 477 9 harmonicPrefix11 (by decide) part12

theorem harmonic_exact : (∑ i∈Ico 93 486,harmonic i)=8681565178701 :=
  harmonicPrefix12

def spatialLimit (h : ℕ) : ℕ := 122373918165



#print axioms harmonic_exact

end OppermannP2.D9Terminal.H1026Wide
