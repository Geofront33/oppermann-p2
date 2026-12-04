import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput2216
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff895
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 2216. -/

namespace OppermannP2.D9Terminal.H2216

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput2216

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff895.output

private def lowerLane : ℕ := packedLowerTail% physical, 2724
private def topLane : ℕ := packedUpperTail% physical, 7025

def rough (h : ℕ) : ℕ := roughRead lowerLane 2724 h
def top (h : ℕ) : ℕ := topRead topLane 7025 h 4384 1075

theorem rough_checked {h : ℕ} (last : h<2249) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<2249) :
    (∑ i∈Ico 1075 1096,markedBitWords (expandQuarter physical) (offset h) 895 4384 i) ≤ top h :=
  top_le (start:=7025) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal895Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint895
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-895 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal895Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 895=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint895

open Lean Elab Term in
elab "terminal895Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper895 : ℕ := terminal895Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 895 4384 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-223]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-223]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper895⟩ 895 4384 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper895 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper895⟩ 895 4384 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 223 start,harmonic i)=a) (room : 223≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 223 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 223 32=908520144632 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 223 255, harmonic i)=908520144632 :=
  (harmonicGroup_eq 223 32).trans part0

private theorem part1 : harmonicGroup 255 32=792717856419 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 223 287, harmonic i)=1701238001051 :=
  append_harmonic 255 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 287 32=682869300962 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 223 319, harmonic i)=2384107302013 :=
  append_harmonic 287 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 319 32=594159237218 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 223 351, harmonic i)=2978266539231 :=
  append_harmonic 319 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 351 32=522082228401 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 223 383, harmonic i)=3500348767632 :=
  append_harmonic 351 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 383 32=463934973619 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 223 415, harmonic i)=3964283741251 :=
  append_harmonic 383 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 415 32=415926919608 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 223 447, harmonic i)=4380210660859 :=
  append_harmonic 415 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 447 32=376381209860 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 223 479, harmonic i)=4756591870719 :=
  append_harmonic 447 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 479 32=344245525039 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 223 511, harmonic i)=5100837395758 :=
  append_harmonic 479 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 511 32=318911669954 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 223 543, harmonic i)=5419749065712 :=
  append_harmonic 511 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 543 32=299881135655 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 223 575, harmonic i)=5719630201367 :=
  append_harmonic 543 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 575 32=283930323643 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 223 607, harmonic i)=6003560525010 :=
  append_harmonic 575 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 607 32=266699171139 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 223 639, harmonic i)=6270259696149 :=
  append_harmonic 607 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 639 32=247328021437 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 223 671, harmonic i)=6517587717586 :=
  append_harmonic 639 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 671 32=229114900425 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 223 703, harmonic i)=6746702618011 :=
  append_harmonic 671 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 703 32=211935144007 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 223 735, harmonic i)=6958637762018 :=
  append_harmonic 703 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 735 32=195511847709 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 223 767, harmonic i)=7154149609727 :=
  append_harmonic 735 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 767 32=180540039180 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 223 799, harmonic i)=7334689648907 :=
  append_harmonic 767 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 799 32=171956793524 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 223 831, harmonic i)=7506646442431 :=
  append_harmonic 799 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 831 32=155416784735 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 223 863, harmonic i)=7662063227166 :=
  append_harmonic 831 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 863 32=136025678262 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 223 895, harmonic i)=7798088905428 :=
  append_harmonic 863 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 895 32=119046256747 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 223 927, harmonic i)=7917135162175 :=
  append_harmonic 895 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 927 32=113897144743 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 223 959, harmonic i)=8031032306918 :=
  append_harmonic 927 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 959 32=110839564299 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 223 991, harmonic i)=8141871871217 :=
  append_harmonic 959 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 991 32=108302951922 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 223 1023, harmonic i)=8250174823139 :=
  append_harmonic 991 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1023 32=106016065394 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 223 1055, harmonic i)=8356190888533 :=
  append_harmonic 1023 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1055 20=64569155330 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 223 1075, harmonic i)=8420760043863 :=
  append_harmonic 1055 20 harmonicPrefix25 (by decide) part26

theorem harmonic_exact : (∑ i∈Ico 223 1075,harmonic i)=8420760043863 :=
  harmonicPrefix26

def spatialLimit (h : ℕ) : ℕ := if h<2228 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 2216≤ h) (last : h<2249) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 4384/scale:ℕ):ℤ) -
      ((8420760043863+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 895 scale+129921264936 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H2216
