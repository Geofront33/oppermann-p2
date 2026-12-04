import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.Analytic.D9CoarseLevels851
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff341
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 851. -/

namespace OppermannP2.D9Terminal.H851

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from OppermannP2.Analytic.D9CoarseLevels851

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff341.output

private def lowerLane : ℕ := packedLowerTail% physical, 5516
private def topLane : ℕ := packedUpperTail% physical, 7109

def rough (h : ℕ) : ℕ := roughRead lowerLane 5516 h
def top (h : ℕ) : ℕ := topRead topLane 7109 h 1673 398

theorem rough_checked {h : ℕ} (last : h<853) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<853) :
    (∑ i∈Ico 398 419,markedBitWords (expandQuarter physical) (offset h) 341 1673 i) ≤ top h :=
  top_le (start:=7109) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal341H851Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint341
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-341 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal341H851Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 341=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint341

open Lean Elab Term in
elab "terminal341H851Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper341 : ℕ := terminal341H851Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 341 1673 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-85]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-85]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper341⟩ 341 1673 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper341 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper341⟩ 341 1673 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 85 start,harmonic i)=a) (room : 85≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 85 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 85 32=2140886762215 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 85 117, harmonic i)=2140886762215 :=
  (harmonicGroup_eq 85 32).trans part0

private theorem part1 : harmonicGroup 117 32=1482260872954 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 85 149, harmonic i)=3623147635169 :=
  append_harmonic 117 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 149 32=1092456069896 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 85 181, harmonic i)=4715603705065 :=
  append_harmonic 149 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 181 32=862585159830 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 85 213, harmonic i)=5578188864895 :=
  append_harmonic 181 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 213 32=733234990405 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 85 245, harmonic i)=6311423855300 :=
  append_harmonic 213 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 245 32=606856344240 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 85 277, harmonic i)=6918280199540 :=
  append_harmonic 245 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 277 32=490622456214 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 85 309, harmonic i)=7408902655754 :=
  append_harmonic 277 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 309 32=383175605589 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 85 341, harmonic i)=7792078261343 :=
  append_harmonic 309 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 341 32=305813234169 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 85 373, harmonic i)=8097891495512 :=
  append_harmonic 341 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 373 25=225021383331 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 85 398, harmonic i)=8322912878843 :=
  append_harmonic 373 25 harmonicPrefix8 (by decide) part9

theorem harmonic_exact : (∑ i∈Ico 85 398,harmonic i)=8322912878843 :=
  harmonicPrefix9

def spatialLimit (h : ℕ) : ℕ := 131783255668



#print axioms harmonic_exact

end OppermannP2.D9Terminal.H851
