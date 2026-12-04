import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1642
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff657
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1642. -/

namespace OppermannP2.D9Terminal.H1642

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1642

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff657.output

private def lowerLane : ℕ := packedLowerTail% physical, 3926
private def topLane : ℕ := packedUpperTail% physical, 7063

def rough (h : ℕ) : ℕ := roughRead lowerLane 3926 h
def top (h : ℕ) : ℕ := topRead topLane 7063 h 3218 784

theorem rough_checked {h : ℕ} (last : h<1648) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1648) :
    (∑ i∈Ico 784 805,markedBitWords (expandQuarter physical) (offset h) 657 3218 i) ≤ top h :=
  top_le (start:=7063) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal657Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint657
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-657 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal657Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 657=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint657

open Lean Elab Term in
elab "terminal657Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper657 : ℕ := terminal657Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 657 3218 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-164]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-164]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper657⟩ 657 3218 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper657 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper657⟩ 657 3218 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 164 start,harmonic i)=a) (room : 164≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 164 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 164 32=1220259043053 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 164 196, harmonic i)=1220259043053 :=
  (harmonicGroup_eq 164 32).trans part0

private theorem part1 : harmonicGroup 196 32=993482924415 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 164 228, harmonic i)=2213741967468 :=
  append_harmonic 196 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 228 32=819006025486 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 164 260, harmonic i)=3032747992954 :=
  append_harmonic 228 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 260 32=687841003355 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 164 292, harmonic i)=3720588996309 :=
  append_harmonic 260 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 292 32=588706748863 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 164 324, harmonic i)=4309295745172 :=
  append_harmonic 292 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 324 32=512478260241 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 164 356, harmonic i)=4821774005413 :=
  append_harmonic 324 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 356 32=454827768237 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 164 388, harmonic i)=5276601773650 :=
  append_harmonic 356 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 388 32=413692904613 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 164 420, harmonic i)=5690294678263 :=
  append_harmonic 388 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 420 32=383733439227 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 164 452, harmonic i)=6074028117490 :=
  append_harmonic 420 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 452 32=350720382089 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 164 484, harmonic i)=6424748499579 :=
  append_harmonic 452 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 484 32=316243865995 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 164 516, harmonic i)=6740992365574 :=
  append_harmonic 484 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 516 32=284344004215 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 164 548, harmonic i)=7025336369789 :=
  append_harmonic 516 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 548 32=253988500199 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 164 580, harmonic i)=7279324869988 :=
  append_harmonic 548 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 580 32=232612919592 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 164 612, harmonic i)=7511937789580 :=
  append_harmonic 580 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 612 32=204110432656 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 164 644, harmonic i)=7716048222236 :=
  append_harmonic 612 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 644 32=168087738207 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 164 676, harmonic i)=7884135960443 :=
  append_harmonic 644 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 676 32=150869541208 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 164 708, harmonic i)=8035005501651 :=
  append_harmonic 676 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 708 32=143308676192 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 164 740, harmonic i)=8178314177843 :=
  append_harmonic 708 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 740 32=133522153521 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 164 772, harmonic i)=8311836331364 :=
  append_harmonic 740 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 772 12=44806593541 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 164 784, harmonic i)=8356642924905 :=
  append_harmonic 772 12 harmonicPrefix18 (by decide) part19

theorem harmonic_exact : (∑ i∈Ico 164 784,harmonic i)=8356642924905 :=
  harmonicPrefix19

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1642)) 46822937561+620

theorem positive_height {h : ℕ} (first : 1642≤ h) (last : h<1648) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 3218/scale:ℕ):ℤ) -
      ((8356642924905+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 657 scale+152435490520 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1642
