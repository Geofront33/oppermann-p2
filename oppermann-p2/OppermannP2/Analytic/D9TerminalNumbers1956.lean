import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1956
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff790
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1956. -/

namespace OppermannP2.D9Terminal.H1956

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1956

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff790.output

private def lowerLane : ℕ := packedLowerTail% physical, 3258
private def topLane : ℕ := packedUpperTail% physical, 7039

def rough (h : ℕ) : ℕ := roughRead lowerLane 3258 h
def top (h : ℕ) : ℕ := topRead topLane 7039 h 3864 945

theorem rough_checked {h : ℕ} (last : h<1982) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1982) :
    (∑ i∈Ico 945 966,markedBitWords (expandQuarter physical) (offset h) 790 3864 i) ≤ top h :=
  top_le (start:=7039) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal790Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint790
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-790 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal790Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 790=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint790

open Lean Elab Term in
elab "terminal790Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper790 : ℕ := terminal790Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 790 3864 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-197]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-197]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper790⟩ 790 3864 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper790 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper790⟩ 790 3864 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 197 start,harmonic i)=a) (room : 197≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 197 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 197 32=1025861668865 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 197 229, harmonic i)=1025861668865 :=
  (harmonicGroup_eq 197 32).trans part0

private theorem part1 : harmonicGroup 229 32=870437645389 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 197 261, harmonic i)=1896299314254 :=
  append_harmonic 229 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 261 32=737481521103 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 197 293, harmonic i)=2633780835357 :=
  append_harmonic 261 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 293 32=632571858670 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 197 325, harmonic i)=3266352694027 :=
  append_harmonic 293 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 325 32=550462128531 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 197 357, harmonic i)=3816814822558 :=
  append_harmonic 325 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 357 32=484939851511 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 197 389, harmonic i)=4301754674069 :=
  append_harmonic 357 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 389 32=432347156097 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 197 421, harmonic i)=4734101830166 :=
  append_harmonic 389 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 421 32=390740838242 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 197 453, harmonic i)=5124842668408 :=
  append_harmonic 421 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 453 32=359148978324 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 197 485, harmonic i)=5483991646732 :=
  append_harmonic 453 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 485 32=335851619914 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 197 517, harmonic i)=5819843266646 :=
  append_harmonic 485 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 517 32=315528176018 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 197 549, harmonic i)=6135371442664 :=
  append_harmonic 517 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 549 32=291117002878 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 197 581, harmonic i)=6426488445542 :=
  append_harmonic 549 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 581 32=267114539088 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 197 613, harmonic i)=6693602984630 :=
  append_harmonic 581 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 613 32=244600214819 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 197 645, harmonic i)=6938203199449 :=
  append_harmonic 613 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 645 32=223332560903 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 197 677, harmonic i)=7161535760352 :=
  append_harmonic 645 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 677 32=204531441126 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 197 709, harmonic i)=7366067201478 :=
  append_harmonic 677 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 709 32=192311034384 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 197 741, harmonic i)=7558378235862 :=
  append_harmonic 709 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 741 32=168822255802 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 197 773, harmonic i)=7727200491664 :=
  append_harmonic 741 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 773 32=144026979295 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 197 805, harmonic i)=7871227470959 :=
  append_harmonic 773 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 805 32=131063916849 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 197 837, harmonic i)=8002291387808 :=
  append_harmonic 805 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 837 32=127067700812 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 197 869, harmonic i)=8129359088620 :=
  append_harmonic 837 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 869 32=123574632823 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 197 901, harmonic i)=8252933721443 :=
  append_harmonic 869 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 901 32=120367109774 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 197 933, harmonic i)=8373300831217 :=
  append_harmonic 901 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 933 12=43789196636 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 197 945, harmonic i)=8417090027853 :=
  append_harmonic 933 12 harmonicPrefix22 (by decide) part23

theorem harmonic_exact : (∑ i∈Ico 197 945,harmonic i)=8417090027853 :=
  harmonicPrefix23

def spatialLimit (h : ℕ) : ℕ := if h<1968 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 1956≤ h) (last : h<1982) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 3864/scale:ℕ):ℤ) -
      ((8417090027853+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 790 scale+130008868231 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1956
