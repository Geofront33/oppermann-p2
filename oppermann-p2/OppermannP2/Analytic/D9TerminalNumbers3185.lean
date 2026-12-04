import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput3185
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff1287
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 3185. -/

namespace OppermannP2.D9Terminal.H3185

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput3185

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff1287.output

private def lowerLane : ℕ := packedLowerTail% physical, 736
private def topLane : ℕ := packedUpperTail% physical, 6977

def rough (h : ℕ) : ℕ := roughRead lowerLane 736 h
def top (h : ℕ) : ℕ := topRead topLane 6977 h 6322 1560

theorem rough_checked {h : ℕ} (last : h<3243) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<3243) :
    (∑ i∈Ico 1560 1581,markedBitWords (expandQuarter physical) (offset h) 1287 6322 i) ≤ top h :=
  top_le (start:=6977) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal1287Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint1287
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-1287 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal1287Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 1287=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint1287

open Lean Elab Term in
elab "terminal1287Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper1287 : ℕ := terminal1287Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 1287 6322 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-321]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-321]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper1287⟩ 1287 6322 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper1287 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper1287⟩ 1287 6322 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 321 start,harmonic i)=a) (room : 321≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 321 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 321 32=647538394496 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 321 353, harmonic i)=647538394496 :=
  (harmonicGroup_eq 321 32).trans part0

private theorem part1 : harmonicGroup 353 32=591485312162 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 321 385, harmonic i)=1239023706658 :=
  append_harmonic 353 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 385 32=530573045111 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 321 417, harmonic i)=1769596751769 :=
  append_harmonic 385 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 417 32=478716321145 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 321 449, harmonic i)=2248313072914 :=
  append_harmonic 417 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 449 32=434023899961 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 321 481, harmonic i)=2682336972875 :=
  append_harmonic 449 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 481 32=395141386250 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 321 513, harmonic i)=3077478359125 :=
  append_harmonic 481 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 513 32=361512596997 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 321 545, harmonic i)=3438990956122 :=
  append_harmonic 513 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 545 32=332660136270 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 321 577, harmonic i)=3771651092392 :=
  append_harmonic 545 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 577 32=307390071311 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 321 609, harmonic i)=4079041163703 :=
  append_harmonic 577 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 609 32=285221652833 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 321 641, harmonic i)=4364262816536 :=
  append_harmonic 609 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 641 32=265815289479 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 321 673, harmonic i)=4630078106015 :=
  append_harmonic 641 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 673 32=248925028640 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 321 705, harmonic i)=4879003134655 :=
  append_harmonic 673 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 705 32=234357406045 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 321 737, harmonic i)=5113360540700 :=
  append_harmonic 705 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 737 32=222029052615 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 321 769, harmonic i)=5335389593315 :=
  append_harmonic 737 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 769 32=211862767673 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 321 801, harmonic i)=5547252360988 :=
  append_harmonic 769 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 801 32=203529306007 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 321 833, harmonic i)=5750781666995 :=
  append_harmonic 801 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 833 32=195981304138 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 321 865, harmonic i)=5946762971133 :=
  append_harmonic 833 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 865 32=188423479051 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 321 897, harmonic i)=6135186450184 :=
  append_harmonic 865 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 897 32=179013501141 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 321 929, harmonic i)=6314199951325 :=
  append_harmonic 897 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 929 32=169871193940 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 321 961, harmonic i)=6484071145265 :=
  append_harmonic 929 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 961 32=161113761828 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 321 993, harmonic i)=6645184907093 :=
  append_harmonic 961 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 993 32=152697331218 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 321 1025, harmonic i)=6797882238311 :=
  append_harmonic 993 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 1025 32=144593962736 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 321 1057, harmonic i)=6942476201047 :=
  append_harmonic 1025 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 1057 32=136722453485 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 321 1089, harmonic i)=7079198654532 :=
  append_harmonic 1057 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 1089 32=129047950071 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 321 1121, harmonic i)=7208246604603 :=
  append_harmonic 1089 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1121 32=122578169772 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 321 1153, harmonic i)=7330824774375 :=
  append_harmonic 1121 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1153 32=119158588785 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 321 1185, harmonic i)=7449983363160 :=
  append_harmonic 1153 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1185 32=112749380952 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 321 1217, harmonic i)=7562732744112 :=
  append_harmonic 1185 32 harmonicPrefix26 (by decide) part27

private theorem part28 : harmonicGroup 1217 32=103447300623 := by decide +kernel

private theorem harmonicPrefix28 : (∑ i∈Ico 321 1249, harmonic i)=7666180044735 :=
  append_harmonic 1217 32 harmonicPrefix27 (by decide) part28

private theorem part29 : harmonicGroup 1249 32=94172098736 := by decide +kernel

private theorem harmonicPrefix29 : (∑ i∈Ico 321 1281, harmonic i)=7760352143471 :=
  append_harmonic 1249 32 harmonicPrefix28 (by decide) part29

private theorem part30 : harmonicGroup 1281 32=85061399906 := by decide +kernel

private theorem harmonicPrefix30 : (∑ i∈Ico 321 1313, harmonic i)=7845413543377 :=
  append_harmonic 1281 32 harmonicPrefix29 (by decide) part30

private theorem part31 : harmonicGroup 1313 32=79640077961 := by decide +kernel

private theorem harmonicPrefix31 : (∑ i∈Ico 321 1345, harmonic i)=7925053621338 :=
  append_harmonic 1313 32 harmonicPrefix30 (by decide) part31

private theorem part32 : harmonicGroup 1345 32=78036836764 := by decide +kernel

private theorem harmonicPrefix32 : (∑ i∈Ico 321 1377, harmonic i)=8003090458102 :=
  append_harmonic 1345 32 harmonicPrefix31 (by decide) part32

private theorem part33 : harmonicGroup 1377 32=76564664045 := by decide +kernel

private theorem harmonicPrefix33 : (∑ i∈Ico 321 1409, harmonic i)=8079655122147 :=
  append_harmonic 1377 32 harmonicPrefix32 (by decide) part33

private theorem part34 : harmonicGroup 1409 32=75239213018 := by decide +kernel

private theorem harmonicPrefix34 : (∑ i∈Ico 321 1441, harmonic i)=8154894335165 :=
  append_harmonic 1409 32 harmonicPrefix33 (by decide) part34

private theorem part35 : harmonicGroup 1441 32=74134941319 := by decide +kernel

private theorem harmonicPrefix35 : (∑ i∈Ico 321 1473, harmonic i)=8229029276484 :=
  append_harmonic 1441 32 harmonicPrefix34 (by decide) part35

private theorem part36 : harmonicGroup 1473 32=73233164462 := by decide +kernel

private theorem harmonicPrefix36 : (∑ i∈Ico 321 1505, harmonic i)=8302262440946 :=
  append_harmonic 1473 32 harmonicPrefix35 (by decide) part36

private theorem part37 : harmonicGroup 1505 32=72564504582 := by decide +kernel

private theorem harmonicPrefix37 : (∑ i∈Ico 321 1537, harmonic i)=8374826945528 :=
  append_harmonic 1505 32 harmonicPrefix36 (by decide) part37

private theorem part38 : harmonicGroup 1537 23=51360780786 := by decide +kernel

private theorem harmonicPrefix38 : (∑ i∈Ico 321 1560, harmonic i)=8426187726314 :=
  append_harmonic 1537 23 harmonicPrefix37 (by decide) part38

theorem harmonic_exact : (∑ i∈Ico 321 1560,harmonic i)=8426187726314 :=
  harmonicPrefix38

def spatialLimit (h : ℕ) : ℕ := if h<3197 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 3185≤ h) (last : h<3243) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 6322/scale:ℕ):ℤ) -
      ((8426187726314+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 1287 scale+123609500206 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H3185
