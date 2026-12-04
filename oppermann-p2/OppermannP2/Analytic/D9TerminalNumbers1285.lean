import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1285
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff518
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1285. -/

namespace OppermannP2.D9Terminal.H1285

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1285

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff518.output

private def lowerLane : ℕ := packedLowerTail% physical, 4642
private def topLane : ℕ := packedUpperTail% physical, 7091

def rough (h : ℕ) : ℕ := roughRead lowerLane 4642 h
def top (h : ℕ) : ℕ := topRead topLane 7091 h 2532 612

theorem rough_checked {h : ℕ} (last : h<1290) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1290) :
    (∑ i∈Ico 612 633,markedBitWords (expandQuarter physical) (offset h) 518 2532 i) ≤ top h :=
  top_le (start:=7091) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal518Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint518
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-518 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal518Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 518=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint518

open Lean Elab Term in
elab "terminal518Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper518 : ℕ := terminal518Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 518 2532 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-129]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-129]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper518⟩ 518 2532 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper518 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper518⟩ 518 2532 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 129 start,harmonic i)=a) (room : 129≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 129 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 129 32=1496426838436 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 129 161, harmonic i)=1496426838436 :=
  (harmonicGroup_eq 129 32).trans part0

private theorem part1 : harmonicGroup 161 32=1169681505540 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 129 193, harmonic i)=2666108343976 :=
  append_harmonic 161 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 193 32=927653895622 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 129 225, harmonic i)=3593762239598 :=
  append_harmonic 193 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 225 32=760233623598 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 129 257, harmonic i)=4353995863196 :=
  append_harmonic 225 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 257 32=642007463000 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 129 289, harmonic i)=4996003326196 :=
  append_harmonic 257 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 289 32=562716631569 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 129 321, harmonic i)=5558719957765 :=
  append_harmonic 289 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 321 32=510094056390 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 129 353, harmonic i)=6068814014155 :=
  append_harmonic 321 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 353 32=456622150545 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 129 385, harmonic i)=6525436164700 :=
  append_harmonic 353 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 385 32=400593653800 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 129 417, harmonic i)=6926029818500 :=
  append_harmonic 385 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 417 32=349687858830 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 129 449, harmonic i)=7275717677330 :=
  append_harmonic 417 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 449 32=310261754578 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 129 481, harmonic i)=7585979431908 :=
  append_harmonic 449 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 481 32=260629353990 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 129 513, harmonic i)=7846608785898 :=
  append_harmonic 481 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 513 32=212746346187 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 129 545, harmonic i)=8059355132085 :=
  append_harmonic 513 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 545 32=202051627582 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 129 577, harmonic i)=8261406759667 :=
  append_harmonic 545 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 577 32=199811227878 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 129 609, harmonic i)=8461217987545 :=
  append_harmonic 577 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 609 3=18767977464 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 129 612, harmonic i)=8479985965009 :=
  append_harmonic 609 3 harmonicPrefix14 (by decide) part15

theorem harmonic_exact : (∑ i∈Ico 129 612,harmonic i)=8479985965009 :=
  harmonicPrefix15

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1285)) 73717695654+483

theorem positive_height {h : ℕ} (first : 1285≤ h) (last : h<1290) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2532/scale:ℕ):ℤ) -
      ((8479985965009+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 518 scale+137218099003 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1285
