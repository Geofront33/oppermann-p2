import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput2249
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff909
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 2249. -/

namespace OppermannP2.D9Terminal.H2249

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput2249

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff909.output

private def lowerLane : ℕ := packedLowerTail% physical, 2656
private def topLane : ℕ := packedUpperTail% physical, 7025

def rough (h : ℕ) : ℕ := roughRead lowerLane 2656 h
def top (h : ℕ) : ℕ := topRead topLane 7025 h 4450 1092

theorem rough_checked {h : ℕ} (last : h<2283) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<2283) :
    (∑ i∈Ico 1092 1113,markedBitWords (expandQuarter physical) (offset h) 909 4450 i) ≤ top h :=
  top_le (start:=7025) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal909Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint909
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-909 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal909Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 909=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint909

open Lean Elab Term in
elab "terminal909Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper909 : ℕ := terminal909Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 909 4450 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-227]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-227]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper909⟩ 909 4450 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper909 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper909⟩ 909 4450 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 227 start,harmonic i)=a) (room : 227≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 227 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 227 32=908730474376 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 227 259, harmonic i)=908730474376 :=
  (harmonicGroup_eq 227 32).trans part0

private theorem part1 : harmonicGroup 259 32=781261432718 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 227 291, harmonic i)=1689991907094 :=
  append_harmonic 259 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 291 32=674428451527 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 227 323, harmonic i)=2364420358621 :=
  append_harmonic 291 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 323 32=587922357463 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 227 355, harmonic i)=2952342716084 :=
  append_harmonic 323 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 355 32=517338627950 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 227 387, harmonic i)=3469681344034 :=
  append_harmonic 355 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 387 32=460313789664 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 227 419, harmonic i)=3929995133698 :=
  append_harmonic 387 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 419 32=413122156036 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 227 451, harmonic i)=4343117289734 :=
  append_harmonic 419 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 451 32=374105730022 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 227 483, harmonic i)=4717223019756 :=
  append_harmonic 451 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 483 32=342244692133 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 227 515, harmonic i)=5059467711889 :=
  append_harmonic 483 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 515 32=316942615515 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 227 547, harmonic i)=5376410327404 :=
  append_harmonic 515 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 547 32=297804978970 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 227 579, harmonic i)=5674215306374 :=
  append_harmonic 547 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 579 32=282077278034 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 227 611, harmonic i)=5956292584408 :=
  append_harmonic 579 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 611 32=265985490702 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 227 643, harmonic i)=6222278075110 :=
  append_harmonic 611 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 643 32=247071099094 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 227 675, harmonic i)=6469349174204 :=
  append_harmonic 643 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 675 32=229221267978 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 227 707, harmonic i)=6698570442182 :=
  append_harmonic 675 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 707 32=212352634271 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 227 739, harmonic i)=6910923076453 :=
  append_harmonic 707 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 739 32=196250872064 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 227 771, harmonic i)=7107173948517 :=
  append_harmonic 739 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 771 32=180909740882 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 227 803, harmonic i)=7288083689399 :=
  append_harmonic 771 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 803 32=171800735011 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 227 835, harmonic i)=7459884424410 :=
  append_harmonic 803 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 835 32=158259405892 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 227 867, harmonic i)=7618143830302 :=
  append_harmonic 835 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 867 32=139459608152 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 227 899, harmonic i)=7757603438454 :=
  append_harmonic 867 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 899 32=121233176170 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 227 931, harmonic i)=7878836614624 :=
  append_harmonic 899 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 931 32=113212698645 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 227 963, harmonic i)=7992049313269 :=
  append_harmonic 931 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 963 32=110202234671 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 227 995, harmonic i)=8102251547940 :=
  append_harmonic 963 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 995 32=107545966872 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 227 1027, harmonic i)=8209797514812 :=
  append_harmonic 995 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1027 32=105366147650 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 227 1059, harmonic i)=8315163662462 :=
  append_harmonic 1027 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1059 32=102649902802 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 227 1091, harmonic i)=8417813565264 :=
  append_harmonic 1059 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1091 1=3162619179 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 227 1092, harmonic i)=8420976184443 :=
  append_harmonic 1091 1 harmonicPrefix26 (by decide) part27

theorem harmonic_exact : (∑ i∈Ico 227 1092,harmonic i)=8420976184443 :=
  harmonicPrefix27

def spatialLimit (h : ℕ) : ℕ := if h<2261 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 2249≤ h) (last : h<2283) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 4450/scale:ℕ):ℤ) -
      ((8420976184443+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 909 scale+128815062811 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H2249
