import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1474
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff595
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1474. -/

namespace OppermannP2.D9Terminal.H1474

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1474

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff595.output

private def lowerLane : ℕ := packedLowerTail% physical, 4248
private def topLane : ℕ := packedUpperTail% physical, 7081

def rough (h : ℕ) : ℕ := roughRead lowerLane 4248 h
def top (h : ℕ) : ℕ := topRead topLane 7081 h 2916 708

theorem rough_checked {h : ℕ} (last : h<1487) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1487) :
    (∑ i∈Ico 708 729,markedBitWords (expandQuarter physical) (offset h) 595 2916 i) ≤ top h :=
  top_le (start:=7081) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal595Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint595
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-595 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal595Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 595=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint595

open Lean Elab Term in
elab "terminal595Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper595 : ℕ := terminal595Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 595 2916 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-148]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-148]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper595⟩ 595 2916 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper595 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper595⟩ 595 2916 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 148 start,harmonic i)=a) (room : 148≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 148 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 148 32=1315945439116 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 148 180, harmonic i)=1315945439116 :=
  (harmonicGroup_eq 148 32).trans part0

private theorem part1 : harmonicGroup 180 32=1069482253639 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 148 212, harmonic i)=2385427692755 :=
  append_harmonic 180 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 212 32=867659892079 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 148 244, harmonic i)=3253087584834 :=
  append_harmonic 212 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 244 32=721492454966 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 148 276, harmonic i)=3974580039800 :=
  append_harmonic 244 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 276 32=613629379490 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 148 308, harmonic i)=4588209419290 :=
  append_harmonic 276 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 308 32=534175806860 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 148 340, harmonic i)=5122385226150 :=
  append_harmonic 308 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 340 32=479001718592 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 148 372, harmonic i)=5601386944742 :=
  append_harmonic 340 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 372 32=440299221076 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 148 404, harmonic i)=6041686165818 :=
  append_harmonic 372 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 404 32=400071992014 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 148 436, harmonic i)=6441758157832 :=
  append_harmonic 404 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 436 32=357224834080 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 148 468, harmonic i)=6798982991912 :=
  append_harmonic 436 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 468 32=318013458260 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 148 500, harmonic i)=7116996450172 :=
  append_harmonic 468 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 500 32=282632588111 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 148 532, harmonic i)=7399629038283 :=
  append_harmonic 500 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 532 32=257680822165 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 148 564, harmonic i)=7657309860448 :=
  append_harmonic 532 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 564 32=214815522766 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 148 596, harmonic i)=7872125383214 :=
  append_harmonic 564 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 596 32=182387597161 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 148 628, harmonic i)=8054512980375 :=
  append_harmonic 596 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 628 32=176051484917 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 148 660, harmonic i)=8230564465292 :=
  append_harmonic 628 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 660 32=173447980313 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 148 692, harmonic i)=8404012445605 :=
  append_harmonic 660 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 692 16=85921063466 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 148 708, harmonic i)=8489933509071 :=
  append_harmonic 692 16 harmonicPrefix16 (by decide) part17

theorem harmonic_exact : (∑ i∈Ico 148 708,harmonic i)=8489933509071 :=
  harmonicPrefix17

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1474)) 140228786227+560

theorem positive_height {h : ℕ} (first : 1474≤ h) (last : h<1487) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2916/scale:ℕ):ℤ) -
      ((8489933509071+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 595 scale+133684730916 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1474
