import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput2283
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff922
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 2283. -/

namespace OppermannP2.D9Terminal.H2283

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput2283

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff922.output

private def lowerLane : ℕ := packedLowerTail% physical, 2586
private def topLane : ℕ := packedUpperTail% physical, 7023

def rough (h : ℕ) : ℕ := roughRead lowerLane 2586 h
def top (h : ℕ) : ℕ := topRead topLane 7023 h 4518 1109

theorem rough_checked {h : ℕ} (last : h<2318) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<2318) :
    (∑ i∈Ico 1109 1130,markedBitWords (expandQuarter physical) (offset h) 922 4518 i) ≤ top h :=
  top_le (start:=7023) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal922Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint922
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-922 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal922Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 922=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint922

open Lean Elab Term in
elab "terminal922Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper922 : ℕ := terminal922Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 922 4518 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-230]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-230]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper922⟩ 922 4518 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper922 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper922⟩ 922 4518 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 230 start,harmonic i)=a) (room : 230≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 230 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 230 32=890547994689 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 230 262, harmonic i)=890547994689 :=
  (harmonicGroup_eq 230 32).trans part0

private theorem part1 : harmonicGroup 262 32=773730861958 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 230 294, harmonic i)=1664278856647 :=
  append_harmonic 262 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 294 32=669072782311 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 230 326, harmonic i)=2333351638958 :=
  append_harmonic 294 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 326 32=584152865618 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 230 358, harmonic i)=2917504504576 :=
  append_harmonic 326 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 358 32=514562547395 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 230 390, harmonic i)=3432067051971 :=
  append_harmonic 358 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 390 32=458231957262 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 230 422, harmonic i)=3890299009233 :=
  append_harmonic 390 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 422 32=411506269071 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 230 454, harmonic i)=4301805278304 :=
  append_harmonic 422 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 454 32=372758072539 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 230 486, harmonic i)=4674563350843 :=
  append_harmonic 454 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 486 32=340916433090 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 230 518, harmonic i)=5015479783933 :=
  append_harmonic 486 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 518 32=315376908023 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 230 550, harmonic i)=5330856691956 :=
  append_harmonic 518 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 550 32=295850913055 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 230 582, harmonic i)=5626707605011 :=
  append_harmonic 550 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 582 32=280285118793 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 230 614, harmonic i)=5906992723804 :=
  append_harmonic 582 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 614 32=265239607801 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 230 646, harmonic i)=6172232331605 :=
  append_harmonic 614 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 646 32=247012703046 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 230 678, harmonic i)=6419245034651 :=
  append_harmonic 646 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 678 32=229484145572 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 230 710, harmonic i)=6648729180223 :=
  append_harmonic 678 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 710 32=212916284887 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 230 742, harmonic i)=6861645465110 :=
  append_harmonic 710 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 742 32=197153859751 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 230 774, harmonic i)=7058799324861 :=
  append_harmonic 742 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 774 32=181971962649 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 230 806, harmonic i)=7240771287510 :=
  append_harmonic 774 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 806 32=170827376267 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 230 838, harmonic i)=7411598663777 :=
  append_harmonic 806 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 838 32=161196938867 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 230 870, harmonic i)=7572795602644 :=
  append_harmonic 838 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 870 32=143180594656 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 230 902, harmonic i)=7715976197300 :=
  append_harmonic 870 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 902 32=124980422535 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 230 934, harmonic i)=7840956619835 :=
  append_harmonic 902 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 934 32=112677808040 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 230 966, harmonic i)=7953634427875 :=
  append_harmonic 934 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 966 32=109428541430 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 230 998, harmonic i)=8063062969305 :=
  append_harmonic 966 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 998 32=106732808664 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 230 1030, harmonic i)=8169795777969 :=
  append_harmonic 998 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1030 32=104477616272 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 230 1062, harmonic i)=8274273394241 :=
  append_harmonic 1030 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1062 32=102352512368 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 230 1094, harmonic i)=8376625906609 :=
  append_harmonic 1062 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1094 15=46767792074 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 230 1109, harmonic i)=8423393698683 :=
  append_harmonic 1094 15 harmonicPrefix26 (by decide) part27

theorem harmonic_exact : (∑ i∈Ico 230 1109,harmonic i)=8423393698683 :=
  harmonicPrefix27

def spatialLimit (h : ℕ) : ℕ := if h<2295 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 2283≤ h) (last : h<2318) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 4518/scale:ℕ):ℤ) -
      ((8423393698683+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 922 scale+130107600919 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H2283
