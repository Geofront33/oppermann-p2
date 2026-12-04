import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput2036
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff823
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 2036. -/

namespace OppermannP2.D9Terminal.H2036

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput2036

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff823.output

private def lowerLane : ℕ := packedLowerTail% physical, 3094
private def topLane : ℕ := packedUpperTail% physical, 7035

def rough (h : ℕ) : ℕ := roughRead lowerLane 3094 h
def top (h : ℕ) : ℕ := topRead topLane 7035 h 4024 985

theorem rough_checked {h : ℕ} (last : h<2064) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<2064) :
    (∑ i∈Ico 985 1006,markedBitWords (expandQuarter physical) (offset h) 823 4024 i) ≤ top h :=
  top_le (start:=7035) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal823Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint823
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-823 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal823Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 823=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint823

open Lean Elab Term in
elab "terminal823Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper823 : ℕ := terminal823Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 823 4024 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-205]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-205]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper823⟩ 823 4024 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper823 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper823⟩ 823 4024 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 205 start,harmonic i)=a) (room : 205≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 205 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 205 32=981036447476 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 205 237, harmonic i)=981036447476 :=
  (harmonicGroup_eq 205 32).trans part0

private theorem part1 : harmonicGroup 237 32=845073081372 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 205 269, harmonic i)=1826109528848 :=
  append_harmonic 237 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 269 32=719936428315 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 205 301, harmonic i)=2546045957163 :=
  append_harmonic 269 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 301 32=620380264377 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 205 333, harmonic i)=3166426221540 :=
  append_harmonic 301 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 333 32=541599709590 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 205 365, harmonic i)=3708025931130 :=
  append_harmonic 333 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 365 32=478460907035 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 205 397, harmonic i)=4186486838165 :=
  append_harmonic 365 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 397 32=427263444196 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 205 429, harmonic i)=4613750282361 :=
  append_harmonic 397 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 429 32=386162243191 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 205 461, harmonic i)=4999912525552 :=
  append_harmonic 429 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 461 32=354106761949 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 205 493, harmonic i)=5354019287501 :=
  append_harmonic 461 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 493 32=330334936891 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 205 525, harmonic i)=5684354224392 :=
  append_harmonic 493 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 525 32=311165388851 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 205 557, harmonic i)=5995519613243 :=
  append_harmonic 525 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 557 32=290658148677 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 205 589, harmonic i)=6286177761920 :=
  append_harmonic 557 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 589 32=267706742352 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 205 621, harmonic i)=6553884504272 :=
  append_harmonic 589 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 621 32=246350421138 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 205 653, harmonic i)=6800234925410 :=
  append_harmonic 621 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 653 32=226087740190 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 205 685, harmonic i)=7026322665600 :=
  append_harmonic 653 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 685 32=206770698643 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 205 717, harmonic i)=7233093364243 :=
  append_harmonic 685 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 717 32=192384924553 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 205 749, harmonic i)=7425478288796 :=
  append_harmonic 717 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 749 32=178725591001 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 205 781, harmonic i)=7604203879797 :=
  append_harmonic 749 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 781 32=155761294545 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 205 813, harmonic i)=7759965174342 :=
  append_harmonic 781 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 813 32=133792537707 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 205 845, harmonic i)=7893757712049 :=
  append_harmonic 813 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 845 32=125060725605 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 205 877, harmonic i)=8018818437654 :=
  append_harmonic 845 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 877 32=121468225145 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 205 909, harmonic i)=8140286662799 :=
  append_harmonic 877 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 909 32=118350479589 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 205 941, harmonic i)=8258637142388 :=
  append_harmonic 909 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 941 32=115441574474 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 205 973, harmonic i)=8374078716862 :=
  append_harmonic 941 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 973 12=42014700834 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 205 985, harmonic i)=8416093417696 :=
  append_harmonic 973 12 harmonicPrefix23 (by decide) part24

theorem harmonic_exact : (∑ i∈Ico 205 985,harmonic i)=8416093417696 :=
  harmonicPrefix24

def spatialLimit (h : ℕ) : ℕ := if h<2048 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 2036≤ h) (last : h<2064) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 4024/scale:ℕ):ℤ) -
      ((8416093417696+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 823 scale+128643047570 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H2036
