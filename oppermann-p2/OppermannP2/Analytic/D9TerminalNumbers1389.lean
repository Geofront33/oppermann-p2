import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1389
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff558
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1389. -/

namespace OppermannP2.D9Terminal.H1389

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1389

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff558.output

private def lowerLane : ℕ := packedLowerTail% physical, 4426
private def topLane : ℕ := packedUpperTail% physical, 7071

def rough (h : ℕ) : ℕ := roughRead lowerLane 4426 h
def top (h : ℕ) : ℕ := topRead topLane 7071 h 2728 661

theorem rough_checked {h : ℕ} (last : h<1398) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1398) :
    (∑ i∈Ico 661 682,markedBitWords (expandQuarter physical) (offset h) 558 2728 i) ≤ top h :=
  top_le (start:=7071) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal558Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint558
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-558 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal558Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 558=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint558

open Lean Elab Term in
elab "terminal558Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper558 : ℕ := terminal558Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 558 2728 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-139]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-139]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper558⟩ 558 2728 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper558 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper558⟩ 558 2728 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 139 start,harmonic i)=a) (room : 139≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 139 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 139 32=1400592563440 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 139 171, harmonic i)=1400592563440 :=
  (harmonicGroup_eq 139 32).trans part0

private theorem part1 : harmonicGroup 171 32=1112812973377 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 139 203, harmonic i)=2513405536817 :=
  append_harmonic 171 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 203 32=893515211963 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 139 235, harmonic i)=3406920748780 :=
  append_harmonic 203 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 235 32=737827912432 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 139 267, harmonic i)=4144748661212 :=
  append_harmonic 235 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 267 32=624298285818 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 139 299, harmonic i)=4769046947030 :=
  append_harmonic 267 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 299 32=542969386639 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 139 331, harmonic i)=5312016333669 :=
  append_harmonic 299 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 331 32=488597965510 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 139 363, harmonic i)=5800614299179 :=
  append_harmonic 331 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 363 32=446154101353 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 139 395, harmonic i)=6246768400532 :=
  append_harmonic 363 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 395 32=396139723834 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 139 427, harmonic i)=6642908124366 :=
  append_harmonic 395 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 427 32=350121697134 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 139 459, harmonic i)=6993029821500 :=
  append_harmonic 427 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 459 32=307590555587 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 139 491, harmonic i)=7300620377087 :=
  append_harmonic 459 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 491 32=278971737809 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 139 523, harmonic i)=7579592114896 :=
  append_harmonic 491 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 523 32=234210432807 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 139 555, harmonic i)=7813802547703 :=
  append_harmonic 523 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 555 32=192288545777 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 139 587, harmonic i)=8006091093480 :=
  append_harmonic 555 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 587 32=181412813627 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 139 619, harmonic i)=8187503907107 :=
  append_harmonic 587 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 619 32=171521420694 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 139 651, harmonic i)=8359025327801 :=
  append_harmonic 619 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 651 10=50309968585 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 139 661, harmonic i)=8409335296386 :=
  append_harmonic 651 10 harmonicPrefix15 (by decide) part16

theorem harmonic_exact : (∑ i∈Ico 139 661,harmonic i)=8409335296386 :=
  harmonicPrefix16

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1389)) 78325093393+522

theorem positive_height {h : ℕ} (first : 1389≤ h) (last : h<1398) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2728/scale:ℕ):ℤ) -
      ((8409335296386+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 558 scale+144396224140 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1389
