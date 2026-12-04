import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1821
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff727
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1821. -/

namespace OppermannP2.D9Terminal.H1821

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1821

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff727.output

private def lowerLane : ℕ := packedLowerTail% physical, 3572
private def topLane : ℕ := packedUpperTail% physical, 7057

def rough (h : ℕ) : ℕ := roughRead lowerLane 3572 h
def top (h : ℕ) : ℕ := topRead topLane 7057 h 3566 871

theorem rough_checked {h : ℕ} (last : h<1825) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1825) :
    (∑ i∈Ico 871 892,markedBitWords (expandQuarter physical) (offset h) 727 3566 i) ≤ top h :=
  top_le (start:=7057) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal727Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint727
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-727 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal727Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 727=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint727

open Lean Elab Term in
elab "terminal727Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper727 : ℕ := terminal727Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 727 3566 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-181]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-181]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper727⟩ 727 3566 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper727 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper727⟩ 727 3566 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 181 start,harmonic i)=a) (room : 181≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 181 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 181 32=1097826134384 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 181 213, harmonic i)=1097826134384 :=
  (harmonicGroup_eq 181 32).trans part0

private theorem part1 : harmonicGroup 213 32=926412660535 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 181 245, harmonic i)=2024238794919 :=
  append_harmonic 213 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 245 32=775363209959 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 181 277, harmonic i)=2799602004878 :=
  append_harmonic 245 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 277 32=658383745349 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 181 309, harmonic i)=3457985750227 :=
  append_harmonic 277 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 309 32=568108200107 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 181 341, harmonic i)=4026093950334 :=
  append_harmonic 309 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 341 32=496763184903 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 181 373, harmonic i)=4522857135237 :=
  append_harmonic 341 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 373 32=440383783702 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 181 405, harmonic i)=4963240918939 :=
  append_harmonic 373 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 405 32=396919439760 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 181 437, harmonic i)=5360160358699 :=
  append_harmonic 405 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 437 32=365361443484 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 181 469, harmonic i)=5725521802183 :=
  append_harmonic 437 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 469 32=341069719102 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 181 501, harmonic i)=6066591521285 :=
  append_harmonic 469 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 501 32=314483883181 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 181 533, harmonic i)=6381075404466 :=
  append_harmonic 501 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 533 32=286241768716 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 181 565, harmonic i)=6667317173182 :=
  append_harmonic 533 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 565 32=260079417528 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 181 597, harmonic i)=6927396590710 :=
  append_harmonic 565 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 597 32=235162055973 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 181 629, harmonic i)=7162558646683 :=
  append_harmonic 597 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 629 32=213527934594 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 181 661, harmonic i)=7376086581277 :=
  append_harmonic 629 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 661 32=198481231386 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 181 693, harmonic i)=7574567812663 :=
  append_harmonic 661 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 693 32=170984959330 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 181 725, harmonic i)=7745552771993 :=
  append_harmonic 693 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 725 32=143629645555 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 181 757, harmonic i)=7889182417548 :=
  append_harmonic 725 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 757 32=131934871133 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 181 789, harmonic i)=8021117288681 :=
  append_harmonic 757 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 789 32=125269834801 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 181 821, harmonic i)=8146387123482 :=
  append_harmonic 789 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 821 32=116619785427 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 181 853, harmonic i)=8263006908909 :=
  append_harmonic 821 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 853 18=58515036215 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 181 871, harmonic i)=8321521945124 :=
  append_harmonic 853 18 harmonicPrefix20 (by decide) part21

theorem harmonic_exact : (∑ i∈Ico 181 871,harmonic i)=8321521945124 :=
  harmonicPrefix21

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1821)) 47687165587+690

theorem positive_height {h : ℕ} (first : 1821≤ h) (last : h<1825) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 3566/scale:ℕ):ℤ) -
      ((8321521945124+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 727 scale+156885164550 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1821
