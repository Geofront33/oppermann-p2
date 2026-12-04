import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput2590
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff1046
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 2590. -/

namespace OppermannP2.D9Terminal.H2590

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput2590

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff1046.output

private def lowerLane : ℕ := packedLowerTail% physical, 1956
private def topLane : ℕ := packedUpperTail% physical, 7005

def rough (h : ℕ) : ℕ := roughRead lowerLane 1956 h
def top (h : ℕ) : ℕ := topRead topLane 7005 h 5132 1262

theorem rough_checked {h : ℕ} (last : h<2633) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<2633) :
    (∑ i∈Ico 1262 1283,markedBitWords (expandQuarter physical) (offset h) 1046 5132 i) ≤ top h :=
  top_le (start:=7005) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal1046Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint1046
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-1046 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal1046Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 1046=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint1046

open Lean Elab Term in
elab "terminal1046Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper1046 : ℕ := terminal1046Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 1046 5132 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-261]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-261]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper1046⟩ 1046 5132 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper1046 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper1046⟩ 1046 5132 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 261 start,harmonic i)=a) (room : 261≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 261 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 261 32=792339387074 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 261 293, harmonic i)=792339387074 :=
  (harmonicGroup_eq 261 32).trans part0

private theorem part1 : harmonicGroup 293 32=700340992275 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 261 325, harmonic i)=1492680379349 :=
  append_harmonic 293 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 325 32=614767966203 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 261 357, harmonic i)=2107448345552 :=
  append_harmonic 325 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 357 32=543980589566 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 261 389, harmonic i)=2651428935118 :=
  append_harmonic 357 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 389 32=484480750039 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 261 421, harmonic i)=3135909685157 :=
  append_harmonic 389 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 421 32=434931846708 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 261 453, harmonic i)=3570841531865 :=
  append_harmonic 421 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 453 32=393491296278 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 261 485, harmonic i)=3964332828143 :=
  append_harmonic 453 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 485 32=358269177119 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 261 517, harmonic i)=4322602005262 :=
  append_harmonic 485 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 517 32=328374069558 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 261 549, harmonic i)=4650976074820 :=
  append_harmonic 517 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 549 32=303216327421 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 261 581, harmonic i)=4954192402241 :=
  append_harmonic 549 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 581 32=282366493537 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 261 613, harmonic i)=5236558895778 :=
  append_harmonic 581 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 613 32=265658623366 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 261 645, harmonic i)=5502217519144 :=
  append_harmonic 613 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 645 32=252602132609 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 261 677, harmonic i)=5754819651753 :=
  append_harmonic 645 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 677 32=241171704711 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 261 709, harmonic i)=5995991356464 :=
  append_harmonic 677 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 709 32=228798034346 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 261 741, harmonic i)=6224789390810 :=
  append_harmonic 709 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 741 32=214537568985 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 261 773, harmonic i)=6439326959795 :=
  append_harmonic 741 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 773 32=201060676003 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 261 805, harmonic i)=6640387635798 :=
  append_harmonic 773 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 805 32=188212405867 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 261 837, harmonic i)=6828600041665 :=
  append_harmonic 805 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 837 32=175928949204 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 261 869, harmonic i)=7004528990869 :=
  append_harmonic 837 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 869 32=164094634725 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 261 901, harmonic i)=7168623625594 :=
  append_harmonic 869 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 901 32=153261847844 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 261 933, harmonic i)=7321885473438 :=
  append_harmonic 901 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 933 32=147415211237 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 261 965, harmonic i)=7469300684675 :=
  append_harmonic 933 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 965 32=136728719360 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 261 997, harmonic i)=7606029404035 :=
  append_harmonic 965 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 997 32=122637221099 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 261 1029, harmonic i)=7728666625134 :=
  append_harmonic 997 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 1029 32=108701460481 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 261 1061, harmonic i)=7837368085615 :=
  append_harmonic 1029 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1061 32=98971569665 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 261 1093, harmonic i)=7936339655280 :=
  append_harmonic 1061 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1093 32=96401528263 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 261 1125, harmonic i)=8032741183543 :=
  append_harmonic 1093 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1125 32=94217927616 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 261 1157, harmonic i)=8126959111159 :=
  append_harmonic 1125 32 harmonicPrefix26 (by decide) part27

private theorem part28 : harmonicGroup 1157 32=92381673848 := by decide +kernel

private theorem harmonicPrefix28 : (∑ i∈Ico 261 1189, harmonic i)=8219340785007 :=
  append_harmonic 1157 32 harmonicPrefix27 (by decide) part28

private theorem part29 : harmonicGroup 1189 32=90817828448 := by decide +kernel

private theorem harmonicPrefix29 : (∑ i∈Ico 261 1221, harmonic i)=8310158613455 :=
  append_harmonic 1189 32 harmonicPrefix28 (by decide) part29

private theorem part30 : harmonicGroup 1221 32=89335286088 := by decide +kernel

private theorem harmonicPrefix30 : (∑ i∈Ico 261 1253, harmonic i)=8399493899543 :=
  append_harmonic 1221 32 harmonicPrefix29 (by decide) part30

private theorem part31 : harmonicGroup 1253 9=24506462141 := by decide +kernel

private theorem harmonicPrefix31 : (∑ i∈Ico 261 1262, harmonic i)=8424000361684 :=
  append_harmonic 1253 9 harmonicPrefix30 (by decide) part31

theorem harmonic_exact : (∑ i∈Ico 261 1262,harmonic i)=8424000361684 :=
  harmonicPrefix31

def spatialLimit (h : ℕ) : ℕ := if h<2602 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 2590≤ h) (last : h<2633) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 5132/scale:ℕ):ℤ) -
      ((8424000361684+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 1046 scale+129052501026 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H2590
