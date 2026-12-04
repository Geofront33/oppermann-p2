import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1209
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff532
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1209. -/

namespace OppermannP2.D9Terminal.H1209

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1209

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff532.output

private def lowerLane : ℕ := packedLowerTail% physical, 4796
private def topLane : ℕ := packedUpperTail% physical, 7065

def rough (h : ℕ) : ℕ := roughRead lowerLane 4796 h
def top (h : ℕ) : ℕ := topRead topLane 7065 h 2351 567

theorem rough_checked {h : ℕ} (last : h<1213) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1213) :
    (∑ i∈Ico 567 588,markedBitWords (expandQuarter physical) (offset h) 532 2351 i) ≤ top h :=
  top_le (start:=7065) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal532Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint532
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-532 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal532Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 532=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint532

open Lean Elab Term in
elab "terminal532Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper532 : ℕ := terminal532Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 532 2351 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-133]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-133]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper532⟩ 532 2351 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper532 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper532⟩ 532 2351 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 133 start,harmonic i)=a) (room : 133≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 133 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 133 32=1463023586865 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 133 165, harmonic i)=1463023586865 :=
  (harmonicGroup_eq 133 32).trans part0

private theorem part1 : harmonicGroup 165 32=1126563545229 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 133 197, harmonic i)=2589587132094 :=
  append_harmonic 165 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 197 32=907332053969 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 133 229, harmonic i)=3496919186063 :=
  append_harmonic 197 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 229 32=763636826371 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 133 261, harmonic i)=4260556012434 :=
  append_harmonic 229 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 261 32=670620498296 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 133 293, harmonic i)=4931176510730 :=
  append_harmonic 261 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 293 32=601526941004 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 133 325, harmonic i)=5532703451734 :=
  append_harmonic 293 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 325 32=537554799490 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 133 357, harmonic i)=6070258251224 :=
  append_harmonic 325 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 357 32=466887600234 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 133 389, harmonic i)=6537145851458 :=
  append_harmonic 357 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 389 32=402022238134 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 133 421, harmonic i)=6939168089592 :=
  append_harmonic 389 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 421 32=350715276724 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 133 453, harmonic i)=7289883366316 :=
  append_harmonic 421 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 453 32=287172001939 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 133 485, harmonic i)=7577055368255 :=
  append_harmonic 453 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 485 32=232093006972 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 133 517, harmonic i)=7809148375227 :=
  append_harmonic 485 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 517 32=214272478848 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 133 549, harmonic i)=8023420854075 :=
  append_harmonic 517 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 549 18=107858680705 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 133 567, harmonic i)=8131279534780 :=
  append_harmonic 549 18 harmonicPrefix12 (by decide) part13

theorem harmonic_exact : (∑ i∈Ico 133 567,harmonic i)=8131279534780 :=
  harmonicPrefix13

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1209)) 42163449154+434

theorem positive_height {h : ℕ} (first : 1209≤ h) (last : h<1213) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2351/scale:ℕ):ℤ) -
      ((8131279534780+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 532 scale+35963168279 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1209
