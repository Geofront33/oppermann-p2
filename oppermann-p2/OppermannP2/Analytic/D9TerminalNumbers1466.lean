import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1466
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff587
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1466. -/

namespace OppermannP2.D9Terminal.H1466

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1466

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff587.output

private def lowerLane : ℕ := packedLowerTail% physical, 4274
private def topLane : ℕ := packedUpperTail% physical, 7067

def rough (h : ℕ) : ℕ := roughRead lowerLane 4274 h
def top (h : ℕ) : ℕ := topRead topLane 7067 h 2876 698

theorem rough_checked {h : ℕ} (last : h<1474) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1474) :
    (∑ i∈Ico 698 719,markedBitWords (expandQuarter physical) (offset h) 587 2876 i) ≤ top h :=
  top_le (start:=7067) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal587Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint587
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-587 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal587Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 587=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint587

open Lean Elab Term in
elab "terminal587Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper587 : ℕ := terminal587Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 587 2876 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-146]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-146]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper587⟩ 587 2876 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper587 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper587⟩ 587 2876 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 146 start,harmonic i)=a) (room : 146≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 146 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 146 32=1330286229583 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 146 178, harmonic i)=1330286229583 :=
  (harmonicGroup_eq 146 32).trans part0

private theorem part1 : harmonicGroup 178 32=1077795781862 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 146 210, harmonic i)=2408082011445 :=
  append_harmonic 178 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 210 32=871994983591 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 146 242, harmonic i)=3280076995036 :=
  append_harmonic 210 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 242 32=722828215807 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 146 274, harmonic i)=4002905210843 :=
  append_harmonic 242 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 274 32=612692060326 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 146 306, harmonic i)=4615597271169 :=
  append_harmonic 274 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 306 32=531271428053 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 146 338, harmonic i)=5146868699222 :=
  append_harmonic 306 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 338 32=474272598287 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 146 370, harmonic i)=5621141297509 :=
  append_harmonic 338 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 370 32=434825971428 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 146 402, harmonic i)=6055967268937 :=
  append_harmonic 370 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 402 32=394408315810 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 146 434, harmonic i)=6450375584747 :=
  append_harmonic 402 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 434 32=351084535833 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 146 466, harmonic i)=6801460120580 :=
  append_harmonic 434 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 466 32=311506853835 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 146 498, harmonic i)=7112966974415 :=
  append_harmonic 466 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 498 32=275712133615 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 146 530, harmonic i)=7388679108030 :=
  append_harmonic 498 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 530 32=249880513308 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 146 562, harmonic i)=7638559621338 :=
  append_harmonic 530 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 562 32=207170798507 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 146 594, harmonic i)=7845730419845 :=
  append_harmonic 562 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 594 32=173618148029 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 146 626, harmonic i)=8019348567874 :=
  append_harmonic 594 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 626 32=163930508017 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 146 658, harmonic i)=8183279075891 :=
  append_harmonic 626 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 658 32=154813788365 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 146 690, harmonic i)=8338092864256 :=
  append_harmonic 658 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 690 8=35970066277 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 146 698, harmonic i)=8374062930533 :=
  append_harmonic 690 8 harmonicPrefix16 (by decide) part17

theorem harmonic_exact : (∑ i∈Ico 146 698,harmonic i)=8374062930533 :=
  harmonicPrefix17

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1466)) 95564886641+552

theorem positive_height {h : ℕ} (first : 1466≤ h) (last : h<1474) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2876/scale:ℕ):ℤ) -
      ((8374062930533+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 587 scale+150696676483 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1466
