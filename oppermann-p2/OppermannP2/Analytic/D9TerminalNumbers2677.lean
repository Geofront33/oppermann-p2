import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput2677
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff1082
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 2677. -/

namespace OppermannP2.D9Terminal.H2677

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput2677

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff1082.output

private def lowerLane : ℕ := packedLowerTail% physical, 1778
private def topLane : ℕ := packedUpperTail% physical, 7003

def rough (h : ℕ) : ℕ := roughRead lowerLane 1778 h
def top (h : ℕ) : ℕ := topRead topLane 7003 h 5306 1306

theorem rough_checked {h : ℕ} (last : h<2722) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<2722) :
    (∑ i∈Ico 1306 1327,markedBitWords (expandQuarter physical) (offset h) 1082 5306 i) ≤ top h :=
  top_le (start:=7003) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal1082Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint1082
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-1082 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal1082Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 1082=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint1082

open Lean Elab Term in
elab "terminal1082Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper1082 : ℕ := terminal1082Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 1082 5306 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-270]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-270]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper1082⟩ 1082 5306 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper1082 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper1082⟩ 1082 5306 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 270 start,harmonic i)=a) (room : 270≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 270 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 270 32=767653279185 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 270 302, harmonic i)=767653279185 :=
  (harmonicGroup_eq 270 32).trans part0

private theorem part1 : harmonicGroup 302 32=681463937477 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 270 334, harmonic i)=1449117216662 :=
  append_harmonic 302 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 334 32=600428414225 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 270 366, harmonic i)=2049545630887 :=
  append_harmonic 334 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 366 32=533081392509 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 270 398, harmonic i)=2582627023396 :=
  append_harmonic 366 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 398 32=476227988329 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 270 430, harmonic i)=3058855011725 :=
  append_harmonic 398 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 430 32=428409382862 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 270 462, harmonic i)=3487264394587 :=
  append_harmonic 430 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 462 32=388407194087 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 270 494, harmonic i)=3875671588674 :=
  append_harmonic 462 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 494 32=354234528774 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 270 526, harmonic i)=4229906117448 :=
  append_harmonic 494 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 526 32=325048482177 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 270 558, harmonic i)=4554954599625 :=
  append_harmonic 526 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 558 32=300264350360 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 270 590, harmonic i)=4855218949985 :=
  append_harmonic 558 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 590 32=279498363012 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 270 622, harmonic i)=5134717312997 :=
  append_harmonic 590 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 622 32=262519274309 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 270 654, harmonic i)=5397236587306 :=
  append_harmonic 622 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 654 32=249114657630 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 270 686, harmonic i)=5646351244936 :=
  append_harmonic 654 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 686 32=237951482477 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 270 718, harmonic i)=5884302727413 :=
  append_harmonic 686 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 718 32=227385853039 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 270 750, harmonic i)=6111688580452 :=
  append_harmonic 718 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 750 32=214353795300 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 270 782, harmonic i)=6326042375752 :=
  append_harmonic 750 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 782 32=201340677937 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 270 814, harmonic i)=6527383053689 :=
  append_harmonic 782 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 814 32=189043153365 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 270 846, harmonic i)=6716426207054 :=
  append_harmonic 814 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 846 32=177237056467 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 270 878, harmonic i)=6893663263521 :=
  append_harmonic 846 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 878 32=165935945088 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 270 910, harmonic i)=7059599208609 :=
  append_harmonic 878 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 910 32=154970217671 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 270 942, harmonic i)=7214569426280 :=
  append_harmonic 910 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 942 32=146059528116 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 270 974, harmonic i)=7360628954396 :=
  append_harmonic 942 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 974 32=140745619403 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 270 1006, harmonic i)=7501374573799 :=
  append_harmonic 974 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 1006 32=129032090818 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 270 1038, harmonic i)=7630406664617 :=
  append_harmonic 1006 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 1038 32=115887738173 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 270 1070, harmonic i)=7746294402790 :=
  append_harmonic 1038 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1070 32=102881618865 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 270 1102, harmonic i)=7849176021655 :=
  append_harmonic 1070 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1102 32=95212680020 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 270 1134, harmonic i)=7944388701675 :=
  append_harmonic 1102 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1134 32=92983463375 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 270 1166, harmonic i)=8037372165050 :=
  append_harmonic 1134 32 harmonicPrefix26 (by decide) part27

private theorem part28 : harmonicGroup 1166 32=90997852337 := by decide +kernel

private theorem harmonicPrefix28 : (∑ i∈Ico 270 1198, harmonic i)=8128370017387 :=
  append_harmonic 1166 32 harmonicPrefix27 (by decide) part28

private theorem part29 : harmonicGroup 1198 32=89241438502 := by decide +kernel

private theorem harmonicPrefix29 : (∑ i∈Ico 270 1230, harmonic i)=8217611455889 :=
  append_harmonic 1198 32 harmonicPrefix28 (by decide) part29

private theorem part30 : harmonicGroup 1230 32=87875662090 := by decide +kernel

private theorem harmonicPrefix30 : (∑ i∈Ico 270 1262, harmonic i)=8305487117979 :=
  append_harmonic 1230 32 harmonicPrefix29 (by decide) part30

private theorem part31 : harmonicGroup 1262 32=86578822823 := by decide +kernel

private theorem harmonicPrefix31 : (∑ i∈Ico 270 1294, harmonic i)=8392065940802 :=
  append_harmonic 1262 32 harmonicPrefix30 (by decide) part31

private theorem part32 : harmonicGroup 1294 12=31695919495 := by decide +kernel

private theorem harmonicPrefix32 : (∑ i∈Ico 270 1306, harmonic i)=8423761860297 :=
  append_harmonic 1294 12 harmonicPrefix31 (by decide) part32

theorem harmonic_exact : (∑ i∈Ico 270 1306,harmonic i)=8423761860297 :=
  harmonicPrefix32

def spatialLimit (h : ℕ) : ℕ := if h<2689 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 2677≤ h) (last : h<2722) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 5306/scale:ℕ):ℤ) -
      ((8423761860297+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 1082 scale+127637973363 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H2677
