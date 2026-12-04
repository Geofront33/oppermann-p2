import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput2429
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff981
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 2429. -/

namespace OppermannP2.D9Terminal.H2429

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput2429

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff981.output

private def lowerLane : ℕ := packedLowerTail% physical, 2288
private def topLane : ℕ := packedUpperTail% physical, 7017

def rough (h : ℕ) : ℕ := roughRead lowerLane 2288 h
def top (h : ℕ) : ℕ := topRead topLane 7017 h 4810 1182

theorem rough_checked {h : ℕ} (last : h<2467) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<2467) :
    (∑ i∈Ico 1182 1203,markedBitWords (expandQuarter physical) (offset h) 981 4810 i) ≤ top h :=
  top_le (start:=7017) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal981Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint981
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-981 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal981Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 981=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint981

open Lean Elab Term in
elab "terminal981Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper981 : ℕ := terminal981Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 981 4810 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-245]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-245]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper981⟩ 981 4810 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper981 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper981⟩ 981 4810 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 245 start,harmonic i)=a) (room : 245≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 245 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 245 32=847109443242 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 245 277, harmonic i)=847109443242 :=
  (harmonicGroup_eq 245 32).trans part0

private theorem part1 : harmonicGroup 277 32=736205548363 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 245 309, harmonic i)=1583314991605 :=
  append_harmonic 277 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 309 32=641504188484 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 245 341, harmonic i)=2224819180089 :=
  append_harmonic 309 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 341 32=563865668533 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 245 373, harmonic i)=2788684848622 :=
  append_harmonic 341 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 373 32=499364985075 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 245 405, harmonic i)=3288049833697 :=
  append_harmonic 373 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 405 32=446560439723 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 245 437, harmonic i)=3734610273420 :=
  append_harmonic 405 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 437 32=402473585572 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 245 469, harmonic i)=4137083858992 :=
  append_harmonic 437 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 469 32=365439285716 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 245 501, harmonic i)=4502523144708 :=
  append_harmonic 469 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 501 32=334467451008 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 245 533, harmonic i)=4836990595716 :=
  append_harmonic 501 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 533 32=308921909729 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 245 565, harmonic i)=5145912505445 :=
  append_harmonic 533 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 565 32=288472412611 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 245 597, harmonic i)=5434384918056 :=
  append_harmonic 565 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 597 32=272758118547 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 245 629, harmonic i)=5707143036603 :=
  append_harmonic 597 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 629 32=259488123222 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 245 661, harmonic i)=5966631159825 :=
  append_harmonic 629 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 661 32=245761092023 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 245 693, harmonic i)=6212392251848 :=
  append_harmonic 661 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 693 32=229529560428 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 245 725, harmonic i)=6441921812276 :=
  append_harmonic 693 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 725 32=214172337683 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 245 757, harmonic i)=6656094149959 :=
  append_harmonic 725 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 757 32=199608514659 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 245 789, harmonic i)=6855702664618 :=
  append_harmonic 757 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 789 32=185722583977 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 245 821, harmonic i)=7041425248595 :=
  append_harmonic 789 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 821 32=172271876523 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 245 853, harmonic i)=7213697125118 :=
  append_harmonic 821 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 853 32=161438222427 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 245 885, harmonic i)=7375135347545 :=
  append_harmonic 853 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 885 32=154323570041 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 245 917, harmonic i)=7529458917586 :=
  append_harmonic 885 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 917 32=139413480384 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 245 949, harmonic i)=7668872397970 :=
  append_harmonic 917 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 949 32=123297218081 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 245 981, harmonic i)=7792169616051 :=
  append_harmonic 949 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 981 32=108822954216 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 245 1013, harmonic i)=7900992570267 :=
  append_harmonic 981 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 1013 32=103930405250 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 245 1045, harmonic i)=8004922975517 :=
  append_harmonic 1013 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1045 32=101357986245 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 245 1077, harmonic i)=8106280961762 :=
  append_harmonic 1045 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1077 32=99187607559 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 245 1109, harmonic i)=8205468569321 :=
  append_harmonic 1077 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1109 32=97295641926 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 245 1141, harmonic i)=8302764211247 :=
  append_harmonic 1109 32 harmonicPrefix26 (by decide) part27

private theorem part28 : harmonicGroup 1141 32=95524015735 := by decide +kernel

private theorem harmonicPrefix28 : (∑ i∈Ico 245 1173, harmonic i)=8398288226982 :=
  append_harmonic 1141 32 harmonicPrefix27 (by decide) part28

private theorem part29 : harmonicGroup 1173 9=26235812098 := by decide +kernel

private theorem harmonicPrefix29 : (∑ i∈Ico 245 1182, harmonic i)=8424524039080 :=
  append_harmonic 1173 9 harmonicPrefix28 (by decide) part29

theorem harmonic_exact : (∑ i∈Ico 245 1182,harmonic i)=8424524039080 :=
  harmonicPrefix29

def spatialLimit (h : ℕ) : ℕ := if h<2441 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 2429≤ h) (last : h<2467) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 4810/scale:ℕ):ℤ) -
      ((8424524039080+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 981 scale+129721760495 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H2429
