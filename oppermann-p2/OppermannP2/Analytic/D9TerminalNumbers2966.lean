import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput2966
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff1198
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 2966. -/

namespace OppermannP2.D9Terminal.H2966

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput2966

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff1198.output

private def lowerLane : ℕ := packedLowerTail% physical, 1184
private def topLane : ℕ := packedUpperTail% physical, 6985

def rough (h : ℕ) : ℕ := roughRead lowerLane 1184 h
def top (h : ℕ) : ℕ := topRead topLane 6985 h 5884 1450

theorem rough_checked {h : ℕ} (last : h<3019) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<3019) :
    (∑ i∈Ico 1450 1471,markedBitWords (expandQuarter physical) (offset h) 1198 5884 i) ≤ top h :=
  top_le (start:=6985) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal1198Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint1198
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-1198 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal1198Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 1198=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint1198

open Lean Elab Term in
elab "terminal1198Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper1198 : ℕ := terminal1198Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 1198 5884 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-299]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-299]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper1198⟩ 1198 5884 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper1198 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper1198⟩ 1198 5884 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 299 start,harmonic i)=a) (room : 299≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 299 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 299 32=697972358518 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 299 331, harmonic i)=697972358518 :=
  (harmonicGroup_eq 299 32).trans part0

private theorem part1 : harmonicGroup 331 32=627208652479 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 299 363, harmonic i)=1325181010997 :=
  append_harmonic 331 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 363 32=558654913692 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 299 395, harmonic i)=1883835924689 :=
  append_harmonic 363 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 395 32=500851970769 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 299 427, harmonic i)=2384687895458 :=
  append_harmonic 395 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 427 32=451457528010 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 299 459, harmonic i)=2836145423468 :=
  append_harmonic 427 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 459 32=408855971618 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 299 491, harmonic i)=3245001395086 :=
  append_harmonic 459 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 491 32=372763570353 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 299 523, harmonic i)=3617764965439 :=
  append_harmonic 491 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 523 32=341730590480 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 299 555, harmonic i)=3959495555919 :=
  append_harmonic 523 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 555 32=314779228224 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 299 587, harmonic i)=4274274784143 :=
  append_harmonic 555 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 587 32=291399396397 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 299 619, harmonic i)=4565674180540 :=
  append_harmonic 587 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 619 32=271221559149 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 299 651, harmonic i)=4836895739689 :=
  append_harmonic 619 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 651 32=253986808899 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 299 683, harmonic i)=5090882548588 :=
  append_harmonic 651 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 683 32=239505367363 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 299 715, harmonic i)=5330387915951 :=
  append_harmonic 683 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 715 32=227741117630 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 299 747, harmonic i)=5558129033581 :=
  append_harmonic 715 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 747 32=218201221296 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 299 779, harmonic i)=5776330254877 :=
  append_harmonic 747 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 779 32=209579059008 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 299 811, harmonic i)=5985909313885 :=
  append_harmonic 779 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 811 32=200386982461 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 299 843, harmonic i)=6186296296346 :=
  append_harmonic 811 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 843 32=189472908713 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 299 875, harmonic i)=6375769205059 :=
  append_harmonic 843 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 875 32=179066914227 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 299 907, harmonic i)=6554836119286 :=
  append_harmonic 875 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 907 32=169112822855 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 299 939, harmonic i)=6723948942141 :=
  append_harmonic 907 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 939 32=159581296298 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 299 971, harmonic i)=6883530238439 :=
  append_harmonic 939 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 971 32=150367068187 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 299 1003, harmonic i)=7033897306626 :=
  append_harmonic 971 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 1003 32=141441045084 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 299 1035, harmonic i)=7175338351710 :=
  append_harmonic 1003 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 1035 32=133179426396 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 299 1067, harmonic i)=7308517778106 :=
  append_harmonic 1035 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 1067 32=128748493552 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 299 1099, harmonic i)=7437266271658 :=
  append_harmonic 1067 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1099 32=122142752135 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 299 1131, harmonic i)=7559409023793 :=
  append_harmonic 1099 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1131 32=111411973306 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 299 1163, harmonic i)=7670820997099 :=
  append_harmonic 1131 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1163 32=100794689528 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 299 1195, harmonic i)=7771615686627 :=
  append_harmonic 1163 32 harmonicPrefix26 (by decide) part27

private theorem part28 : harmonicGroup 1195 32=90364569392 := by decide +kernel

private theorem harmonicPrefix28 : (∑ i∈Ico 299 1227, harmonic i)=7861980256019 :=
  append_harmonic 1195 32 harmonicPrefix27 (by decide) part28

private theorem part29 : harmonicGroup 1227 32=85362828650 := by decide +kernel

private theorem harmonicPrefix29 : (∑ i∈Ico 299 1259, harmonic i)=7947343084669 :=
  append_harmonic 1227 32 harmonicPrefix28 (by decide) part29

private theorem part30 : harmonicGroup 1259 32=83532920570 := by decide +kernel

private theorem harmonicPrefix30 : (∑ i∈Ico 299 1291, harmonic i)=8030876005239 :=
  append_harmonic 1259 32 harmonicPrefix29 (by decide) part30

private theorem part31 : harmonicGroup 1291 32=81877998291 := by decide +kernel

private theorem harmonicPrefix31 : (∑ i∈Ico 299 1323, harmonic i)=8112754003530 :=
  append_harmonic 1291 32 harmonicPrefix30 (by decide) part31

private theorem part32 : harmonicGroup 1323 32=80435995162 := by decide +kernel

private theorem harmonicPrefix32 : (∑ i∈Ico 299 1355, harmonic i)=8193189998692 :=
  append_harmonic 1323 32 harmonicPrefix31 (by decide) part32

private theorem part33 : harmonicGroup 1355 32=79256869945 := by decide +kernel

private theorem harmonicPrefix33 : (∑ i∈Ico 299 1387, harmonic i)=8272446868637 :=
  append_harmonic 1355 32 harmonicPrefix32 (by decide) part33

private theorem part34 : harmonicGroup 1387 32=78346392607 := by decide +kernel

private theorem harmonicPrefix34 : (∑ i∈Ico 299 1419, harmonic i)=8350793261244 :=
  append_harmonic 1387 32 harmonicPrefix33 (by decide) part34

private theorem part35 : harmonicGroup 1419 31=74712534286 := by decide +kernel

private theorem harmonicPrefix35 : (∑ i∈Ico 299 1450, harmonic i)=8425505795530 :=
  append_harmonic 1419 31 harmonicPrefix34 (by decide) part35

theorem harmonic_exact : (∑ i∈Ico 299 1450,harmonic i)=8425505795530 :=
  harmonicPrefix35

def spatialLimit (h : ℕ) : ℕ := if h<2978 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 2966≤ h) (last : h<3019) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 5884/scale:ℕ):ℤ) -
      ((8425505795530+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 1198 scale+126304704024 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H2966
