import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput2722
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff1100
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 2722. -/

namespace OppermannP2.D9Terminal.H2722

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput2722

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff1100.output

private def lowerLane : ℕ := packedLowerTail% physical, 1686
private def topLane : ℕ := packedUpperTail% physical, 6999

def rough (h : ℕ) : ℕ := roughRead lowerLane 1686 h
def top (h : ℕ) : ℕ := topRead topLane 6999 h 5396 1328

theorem rough_checked {h : ℕ} (last : h<2768) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<2768) :
    (∑ i∈Ico 1328 1349,markedBitWords (expandQuarter physical) (offset h) 1100 5396 i) ≤ top h :=
  top_le (start:=6999) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal1100Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint1100
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-1100 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal1100Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 1100=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint1100

open Lean Elab Term in
elab "terminal1100Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper1100 : ℕ := terminal1100Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 1100 5396 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-275]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-275]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper1100⟩ 1100 5396 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper1100 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper1100⟩ 1100 5396 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 275 start,harmonic i)=a) (room : 275≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 275 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 275 32=767138509584 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 275 307, harmonic i)=767138509584 :=
  (harmonicGroup_eq 275 32).trans part0

private theorem part1 : harmonicGroup 307 32=671096458378 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 275 339, harmonic i)=1438234967962 :=
  append_harmonic 307 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 339 32=592462313741 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 275 371, harmonic i)=2030697281703 :=
  append_harmonic 339 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 371 32=526903981706 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 275 403, harmonic i)=2557601263409 :=
  append_harmonic 371 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 403 32=471453543866 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 275 435, harmonic i)=3029054807275 :=
  append_harmonic 403 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 435 32=424589183532 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 275 467, harmonic i)=3453643990807 :=
  append_harmonic 435 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 467 32=385363062687 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 275 499, harmonic i)=3839007053494 :=
  append_harmonic 467 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 499 32=351764229156 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 275 531, harmonic i)=4190771282650 :=
  append_harmonic 499 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 531 32=322993310997 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 275 563, harmonic i)=4513764593647 :=
  append_harmonic 531 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 563 32=298470863217 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 275 595, harmonic i)=4812235456864 :=
  append_harmonic 563 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 595 32=277794270474 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 275 627, harmonic i)=5090029727338 :=
  append_harmonic 595 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 627 32=260724247742 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 275 659, harmonic i)=5350753975080 :=
  append_harmonic 627 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 659 32=247165672540 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 275 691, harmonic i)=5597919647620 :=
  append_harmonic 659 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 691 32=236097606596 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 275 723, harmonic i)=5834017254216 :=
  append_harmonic 691 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 723 32=226005722741 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 275 755, harmonic i)=6060022976957 :=
  append_harmonic 723 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 755 32=213886378943 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 275 787, harmonic i)=6273909355900 :=
  append_harmonic 755 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 787 32=201144869201 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 275 819, harmonic i)=6475054225101 :=
  append_harmonic 787 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 819 32=189105010329 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 275 851, harmonic i)=6664159235430 :=
  append_harmonic 819 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 851 32=177568103597 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 275 883, harmonic i)=6841727339027 :=
  append_harmonic 851 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 883 32=166506249222 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 275 915, harmonic i)=7008233588249 :=
  append_harmonic 883 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 915 32=155792034691 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 275 947, harmonic i)=7164025622940 :=
  append_harmonic 915 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 947 32=145903094374 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 275 979, harmonic i)=7309928717314 :=
  append_harmonic 947 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 979 32=140504054640 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 275 1011, harmonic i)=7450432771954 :=
  append_harmonic 979 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 1011 32=131834487037 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 275 1043, harmonic i)=7582267258991 :=
  append_harmonic 1011 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 1043 32=119058407296 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 275 1075, harmonic i)=7701325666287 :=
  append_harmonic 1043 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1075 32=106343701608 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 275 1107, harmonic i)=7807669367895 :=
  append_harmonic 1075 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1107 32=95496792514 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 275 1139, harmonic i)=7903166160409 :=
  append_harmonic 1107 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1139 32=92325687455 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 275 1171, harmonic i)=7995491847864 :=
  append_harmonic 1139 32 harmonicPrefix26 (by decide) part27

private theorem part28 : harmonicGroup 1171 32=90271917364 := by decide +kernel

private theorem harmonicPrefix28 : (∑ i∈Ico 275 1203, harmonic i)=8085763765228 :=
  append_harmonic 1171 32 harmonicPrefix27 (by decide) part28

private theorem part29 : harmonicGroup 1203 32=88480291224 := by decide +kernel

private theorem harmonicPrefix29 : (∑ i∈Ico 275 1235, harmonic i)=8174244056452 :=
  append_harmonic 1203 32 harmonicPrefix28 (by decide) part29

private theorem part30 : harmonicGroup 1235 32=86990443016 := by decide +kernel

private theorem harmonicPrefix30 : (∑ i∈Ico 275 1267, harmonic i)=8261234499468 :=
  append_harmonic 1235 32 harmonicPrefix29 (by decide) part30

private theorem part31 : harmonicGroup 1267 32=85744797747 := by decide +kernel

private theorem harmonicPrefix31 : (∑ i∈Ico 275 1299, harmonic i)=8346979297215 :=
  append_harmonic 1267 32 harmonicPrefix30 (by decide) part31

private theorem part32 : harmonicGroup 1299 29=76227545753 := by decide +kernel

private theorem harmonicPrefix32 : (∑ i∈Ico 275 1328, harmonic i)=8423206842968 :=
  append_harmonic 1299 29 harmonicPrefix31 (by decide) part32

theorem harmonic_exact : (∑ i∈Ico 275 1328,harmonic i)=8423206842968 :=
  harmonicPrefix32

def spatialLimit (h : ℕ) : ℕ := if h<2734 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 2722≤ h) (last : h<2768) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 5396/scale:ℕ):ℤ) -
      ((8423206842968+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 1100 scale+127546274770 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H2722
