import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput2354
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff951
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 2354. -/

namespace OppermannP2.D9Terminal.H2354

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput2354

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff951.output

private def lowerLane : ℕ := packedLowerTail% physical, 2440
private def topLane : ℕ := packedUpperTail% physical, 7017

def rough (h : ℕ) : ℕ := roughRead lowerLane 2440 h
def top (h : ℕ) : ℕ := topRead topLane 7017 h 4660 1144

theorem rough_checked {h : ℕ} (last : h<2391) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<2391) :
    (∑ i∈Ico 1144 1165,markedBitWords (expandQuarter physical) (offset h) 951 4660 i) ≤ top h :=
  top_le (start:=7017) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal951Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint951
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-951 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal951Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 951=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint951

open Lean Elab Term in
elab "terminal951Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper951 : ℕ := terminal951Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 951 4660 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-237]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-237]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper951⟩ 951 4660 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper951 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper951⟩ 951 4660 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 237 start,harmonic i)=a) (room : 237≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 237 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 237 32=859048811925 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 237 269, harmonic i)=859048811925 :=
  (harmonicGroup_eq 237 32).trans part0

private theorem part1 : harmonicGroup 269 32=756095647395 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 237 301, harmonic i)=1615144459320 :=
  append_harmonic 269 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 301 32=656226005993 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 237 333, harmonic i)=2271370465313 :=
  append_harmonic 301 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 333 32=574844707944 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 237 365, harmonic i)=2846215173257 :=
  append_harmonic 333 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 365 32=507661533898 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 237 397, harmonic i)=3353876707155 :=
  append_harmonic 365 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 397 32=452995907574 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 237 429, harmonic i)=3806872614729 :=
  append_harmonic 397 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 429 32=407500188254 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 237 461, harmonic i)=4214372802983 :=
  append_harmonic 429 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 461 32=369519921411 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 237 493, harmonic i)=4583892724394 :=
  append_harmonic 461 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 493 32=338001202020 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 237 525, harmonic i)=4921893926414 :=
  append_harmonic 493 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 525 32=312374438550 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 237 557, harmonic i)=5234268364964 :=
  append_harmonic 525 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 557 32=292309351715 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 237 589, harmonic i)=5526577716679 :=
  append_harmonic 557 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 589 32=276733706647 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 237 621, harmonic i)=5803311423326 :=
  append_harmonic 589 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 621 32=263048419803 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 237 653, harmonic i)=6066359843129 :=
  append_harmonic 621 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 653 32=246781578759 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 237 685, harmonic i)=6313141421888 :=
  append_harmonic 653 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 685 32=229878922442 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 237 717, harmonic i)=6543020344330 :=
  append_harmonic 685 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 717 32=213904427631 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 237 749, harmonic i)=6756924771961 :=
  append_harmonic 717 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 749 32=198775464820 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 237 781, harmonic i)=6955700236781 :=
  append_harmonic 749 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 781 32=184191636308 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 237 813, harmonic i)=7139891873089 :=
  append_harmonic 781 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 813 32=170585998570 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 237 845, harmonic i)=7310477871659 :=
  append_harmonic 813 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 845 32=162936261859 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 237 877, harmonic i)=7473414133518 :=
  append_harmonic 845 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 877 32=149942513480 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 237 909, harmonic i)=7623356646998 :=
  append_harmonic 877 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 909 32=132726992099 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 237 941, harmonic i)=7756083639097 :=
  append_harmonic 909 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 941 32=115994734725 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 237 973, harmonic i)=7872078373822 :=
  append_harmonic 941 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 973 32=108143851804 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 237 1005, harmonic i)=7980222225626 :=
  append_harmonic 973 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 1005 32=105328340531 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 237 1037, harmonic i)=8085550566157 :=
  append_harmonic 1005 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1037 32=102917662435 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 237 1069, harmonic i)=8188468228592 :=
  append_harmonic 1037 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1069 32=100817414363 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 237 1101, harmonic i)=8289285642955 :=
  append_harmonic 1069 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1101 32=98942097653 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 237 1133, harmonic i)=8388227740608 :=
  append_harmonic 1101 32 harmonicPrefix26 (by decide) part27

private theorem part28 : harmonicGroup 1133 11=33090749290 := by decide +kernel

private theorem harmonicPrefix28 : (∑ i∈Ico 237 1144, harmonic i)=8421318489898 :=
  append_harmonic 1133 11 harmonicPrefix27 (by decide) part28

theorem harmonic_exact : (∑ i∈Ico 237 1144,harmonic i)=8421318489898 :=
  harmonicPrefix28

def spatialLimit (h : ℕ) : ℕ := if h<2366 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 2354≤ h) (last : h<2391) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 4660/scale:ℕ):ℤ) -
      ((8421318489898+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 951 scale+129326175774 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H2354
