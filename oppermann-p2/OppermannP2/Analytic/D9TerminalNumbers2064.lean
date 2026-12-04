import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput2064
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff834
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 2064. -/

namespace OppermannP2.D9Terminal.H2064

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput2064

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff834.output

private def lowerLane : ℕ := packedLowerTail% physical, 3036
private def topLane : ℕ := packedUpperTail% physical, 7033

def rough (h : ℕ) : ℕ := roughRead lowerLane 3036 h
def top (h : ℕ) : ℕ := topRead topLane 7033 h 4080 999

theorem rough_checked {h : ℕ} (last : h<2093) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<2093) :
    (∑ i∈Ico 999 1020,markedBitWords (expandQuarter physical) (offset h) 834 4080 i) ≤ top h :=
  top_le (start:=7033) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal834Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint834
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-834 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal834Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 834=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint834

open Lean Elab Term in
elab "terminal834Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper834 : ℕ := terminal834Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 834 4080 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-208]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-208]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper834⟩ 834 4080 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper834 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper834⟩ 834 4080 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 208 start,harmonic i)=a) (room : 208≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 208 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 208 32=976345268310 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 208 240, harmonic i)=976345268310 :=
  (harmonicGroup_eq 208 32).trans part0

private theorem part1 : harmonicGroup 240 32=835621083487 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 208 272, harmonic i)=1811966351797 :=
  append_harmonic 240 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 272 32=713219300653 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 208 304, harmonic i)=2525185652450 :=
  append_harmonic 272 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 304 32=615586624726 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 208 336, harmonic i)=3140772277176 :=
  append_harmonic 304 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 336 32=538025535949 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 208 368, harmonic i)=3678797813125 :=
  append_harmonic 336 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 368 32=475765004403 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 208 400, harmonic i)=4154562817528 :=
  append_harmonic 368 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 400 32=425125917976 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 208 432, harmonic i)=4579688735504 :=
  append_harmonic 400 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 432 32=384247782079 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 208 464, harmonic i)=4963936517583 :=
  append_harmonic 432 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 464 32=352107663020 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 208 496, harmonic i)=5316044180603 :=
  append_harmonic 464 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 496 32=328135362475 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 208 528, harmonic i)=5644179543078 :=
  append_harmonic 496 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 528 32=309167091132 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 208 560, harmonic i)=5953346634210 :=
  append_harmonic 528 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 560 32=289926798345 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 208 592, harmonic i)=6243273432555 :=
  append_harmonic 560 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 592 32=267491264934 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 208 624, harmonic i)=6510764697489 :=
  append_harmonic 592 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 624 32=246463519262 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 208 656, harmonic i)=6757228216751 :=
  append_harmonic 624 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 656 32=226616751876 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 208 688, harmonic i)=6983844968627 :=
  append_harmonic 656 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 688 32=207656487362 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 208 720, harmonic i)=7191501455989 :=
  append_harmonic 688 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 720 32=191797181593 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 208 752, harmonic i)=7383298637582 :=
  append_harmonic 720 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 752 32=180643142435 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 208 784, harmonic i)=7563941780017 :=
  append_harmonic 752 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 784 32=159114410883 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 208 816, harmonic i)=7723056190900 :=
  append_harmonic 784 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 816 32=136958234802 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 208 848, harmonic i)=7860014425702 :=
  append_harmonic 816 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 848 32=124356699488 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 208 880, harmonic i)=7984371125190 :=
  append_harmonic 848 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 880 32=120625607831 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 208 912, harmonic i)=8104996733021 :=
  append_harmonic 880 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 912 32=117496142738 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 208 944, harmonic i)=8222492875759 :=
  append_harmonic 912 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 944 32=114764367944 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 208 976, harmonic i)=8337257243703 :=
  append_harmonic 944 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 976 23=80120112788 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 208 999, harmonic i)=8417377356491 :=
  append_harmonic 976 23 harmonicPrefix23 (by decide) part24

theorem harmonic_exact : (∑ i∈Ico 208 999,harmonic i)=8417377356491 :=
  harmonicPrefix24

def spatialLimit (h : ℕ) : ℕ := if h<2076 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 2064≤ h) (last : h<2093) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 4080/scale:ℕ):ℤ) -
      ((8417377356491+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 834 scale+129347735298 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H2064
