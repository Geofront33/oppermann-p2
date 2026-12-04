import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput2816
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff1138
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 2816. -/

namespace OppermannP2.D9Terminal.H2816

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput2816

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff1138.output

private def lowerLane : ℕ := packedLowerTail% physical, 1492
private def topLane : ℕ := packedUpperTail% physical, 6993

def rough (h : ℕ) : ℕ := roughRead lowerLane 1492 h
def top (h : ℕ) : ℕ := topRead topLane 6993 h 5584 1375

theorem rough_checked {h : ℕ} (last : h<2865) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<2865) :
    (∑ i∈Ico 1375 1396,markedBitWords (expandQuarter physical) (offset h) 1138 5584 i) ≤ top h :=
  top_le (start:=6993) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal1138Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint1138
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-1138 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal1138Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 1138=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint1138

open Lean Elab Term in
elab "terminal1138Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper1138 : ℕ := terminal1138Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 1138 5584 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-284]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-284]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper1138⟩ 1138 5584 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper1138 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper1138⟩ 1138 5584 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 284 start,harmonic i)=a) (room : 284≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 284 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 284 32=732320365928 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 284 316, harmonic i)=732320365928 :=
  (harmonicGroup_eq 284 32).trans part0

private theorem part1 : harmonicGroup 316 32=654130758814 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 284 348, harmonic i)=1386451124742 :=
  append_harmonic 316 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 348 32=579533117004 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 284 380, harmonic i)=1965984241746 :=
  append_harmonic 348 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 380 32=517067199290 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 284 412, harmonic i)=2483051441036 :=
  append_harmonic 380 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 412 32=463981776464 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 284 444, harmonic i)=2947033217500 :=
  append_harmonic 412 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 444 32=418726707370 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 284 476, harmonic i)=3365759924870 :=
  append_harmonic 444 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 476 32=380732976827 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 284 508, harmonic i)=3746492901697 :=
  append_harmonic 476 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 508 32=348118198522 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 284 540, harmonic i)=4094611100219 :=
  append_harmonic 508 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 540 32=320015986491 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 284 572, harmonic i)=4414627086710 :=
  append_harmonic 540 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 572 32=295872446133 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 284 604, harmonic i)=4710499532843 :=
  append_harmonic 572 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 604 32=275304251781 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 284 636, harmonic i)=4985803784624 :=
  append_harmonic 604 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 636 32=258052788072 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 284 668, harmonic i)=5243856572696 :=
  append_harmonic 636 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 668 32=244019908665 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 284 700, harmonic i)=5487876481361 :=
  append_harmonic 668 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 700 32=232869719973 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 284 732, harmonic i)=5720746201334 :=
  append_harmonic 700 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 732 32=223047122907 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 284 764, harmonic i)=5943793324241 :=
  append_harmonic 732 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 764 32=213241773746 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 284 796, harmonic i)=6157035097987 :=
  append_harmonic 764 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 796 32=201186377077 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 284 828, harmonic i)=6358221475064 :=
  append_harmonic 796 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 828 32=189563066774 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 284 860, harmonic i)=6547784541838 :=
  append_harmonic 828 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 860 32=178492198512 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 284 892, harmonic i)=6726276740350 :=
  append_harmonic 860 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 892 32=167922555869 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 284 924, harmonic i)=6894199296219 :=
  append_harmonic 892 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 924 32=157704638597 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 284 956, harmonic i)=7051903934816 :=
  append_harmonic 924 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 956 32=147799707034 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 284 988, harmonic i)=7199703641850 :=
  append_harmonic 956 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 988 32=139293013442 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 284 1020, harmonic i)=7338996655292 :=
  append_harmonic 988 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 1020 32=134724233013 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 284 1052, harmonic i)=7473720888305 :=
  append_harmonic 1020 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 1052 32=125292217264 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 284 1084, harmonic i)=7599013105569 :=
  append_harmonic 1052 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1084 32=113344862276 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 284 1116, harmonic i)=7712357967845 :=
  append_harmonic 1084 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1116 32=101578903724 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 284 1148, harmonic i)=7813936871569 :=
  append_harmonic 1116 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1148 32=91852162511 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 284 1180, harmonic i)=7905789034080 :=
  append_harmonic 1148 32 harmonicPrefix26 (by decide) part27

private theorem part28 : harmonicGroup 1180 32=89060084649 := by decide +kernel

private theorem harmonicPrefix28 : (∑ i∈Ico 284 1212, harmonic i)=7994849118729 :=
  append_harmonic 1180 32 harmonicPrefix27 (by decide) part28

private theorem part29 : harmonicGroup 1212 32=87164605738 := by decide +kernel

private theorem harmonicPrefix29 : (∑ i∈Ico 284 1244, harmonic i)=8082013724467 :=
  append_harmonic 1212 32 harmonicPrefix28 (by decide) part29

private theorem part30 : harmonicGroup 1244 32=85458169635 := by decide +kernel

private theorem harmonicPrefix30 : (∑ i∈Ico 284 1276, harmonic i)=8167471894102 :=
  append_harmonic 1244 32 harmonicPrefix29 (by decide) part30

private theorem part31 : harmonicGroup 1276 32=84063548442 := by decide +kernel

private theorem harmonicPrefix31 : (∑ i∈Ico 284 1308, harmonic i)=8251535442544 :=
  append_harmonic 1276 32 harmonicPrefix30 (by decide) part31

private theorem part32 : harmonicGroup 1308 32=82900967759 := by decide +kernel

private theorem harmonicPrefix32 : (∑ i∈Ico 284 1340, harmonic i)=8334436410303 :=
  append_harmonic 1308 32 harmonicPrefix31 (by decide) part32

private theorem part33 : harmonicGroup 1340 32=81581363413 := by decide +kernel

private theorem harmonicPrefix33 : (∑ i∈Ico 284 1372, harmonic i)=8416017773716 :=
  append_harmonic 1340 32 harmonicPrefix32 (by decide) part33

private theorem part34 : harmonicGroup 1372 3=7503641430 := by decide +kernel

private theorem harmonicPrefix34 : (∑ i∈Ico 284 1375, harmonic i)=8423521415146 :=
  append_harmonic 1372 3 harmonicPrefix33 (by decide) part34

theorem harmonic_exact : (∑ i∈Ico 284 1375,harmonic i)=8423521415146 :=
  harmonicPrefix34

def spatialLimit (h : ℕ) : ℕ := if h<2828 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 2816≤ h) (last : h<2865) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 5584/scale:ℕ):ℤ) -
      ((8423521415146+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 1138 scale+127119192797 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H2816
