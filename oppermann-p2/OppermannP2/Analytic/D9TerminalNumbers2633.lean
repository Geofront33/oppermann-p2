import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput2633
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff1064
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 2633. -/

namespace OppermannP2.D9Terminal.H2633

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput2633

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff1064.output

private def lowerLane : ℕ := packedLowerTail% physical, 1868
private def topLane : ℕ := packedUpperTail% physical, 7005

def rough (h : ℕ) : ℕ := roughRead lowerLane 1868 h
def top (h : ℕ) : ℕ := topRead topLane 7005 h 5218 1284

theorem rough_checked {h : ℕ} (last : h<2677) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<2677) :
    (∑ i∈Ico 1284 1305,markedBitWords (expandQuarter physical) (offset h) 1064 5218 i) ≤ top h :=
  top_le (start:=7005) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal1064Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint1064
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-1064 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal1064Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 1064=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint1064

open Lean Elab Term in
elab "terminal1064Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper1064 : ℕ := terminal1064Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 1064 5218 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-266]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-266]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper1064⟩ 1064 5218 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper1064 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper1064⟩ 1064 5218 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 266 start,harmonic i)=a) (room : 266≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 266 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 266 32=791298788710 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 266 298, harmonic i)=791298788710 :=
  (harmonicGroup_eq 266 32).trans part0

private theorem part1 : harmonicGroup 298 32=689320038263 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 266 330, harmonic i)=1480618826973 :=
  append_harmonic 298 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 330 32=606313295338 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 266 362, harmonic i)=2086932122311 :=
  append_harmonic 330 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 362 32=537473000650 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 266 394, harmonic i)=2624405122961 :=
  append_harmonic 362 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 394 32=479463499565 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 266 426, harmonic i)=3103868622526 :=
  append_harmonic 394 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 426 32=430946864867 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 266 458, harmonic i)=3534815487393 :=
  append_harmonic 426 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 458 32=390343282839 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 266 490, harmonic i)=3925158770232 :=
  append_harmonic 458 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 490 32=355741368366 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 266 522, harmonic i)=4280900138598 :=
  append_harmonic 490 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 522 32=326297374388 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 266 554, harmonic i)=4607197512986 :=
  append_harmonic 522 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 554 32=301383143301 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 266 586, harmonic i)=4908580656287 :=
  append_harmonic 554 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 586 32=280629268296 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 266 618, harmonic i)=5189209924583 :=
  append_harmonic 586 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 618 32=263833601790 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 266 650, harmonic i)=5453043526373 :=
  append_harmonic 618 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 650 32=250702991126 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 266 682, harmonic i)=5703746517499 :=
  append_harmonic 650 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 682 32=239408940611 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 266 714, harmonic i)=5943155458110 :=
  append_harmonic 682 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 714 32=228094152722 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 266 746, harmonic i)=6171249610832 :=
  append_harmonic 714 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 746 32=214261799363 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 266 778, harmonic i)=6385511410195 :=
  append_harmonic 746 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 778 32=201054176143 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 266 810, harmonic i)=6586565586338 :=
  append_harmonic 778 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 810 32=188493860859 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 266 842, harmonic i)=6775059447197 :=
  append_harmonic 810 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 842 32=176463844363 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 266 874, harmonic i)=6951523291560 :=
  append_harmonic 842 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 874 32=164892535689 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 266 906, harmonic i)=7116415827249 :=
  append_harmonic 874 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 906 32=153710565863 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 266 938, harmonic i)=7270126393112 :=
  append_harmonic 906 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 938 32=146700203544 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 266 970, harmonic i)=7416826596656 :=
  append_harmonic 938 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 970 32=139247614426 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 266 1002, harmonic i)=7556074211082 :=
  append_harmonic 970 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 1002 32=125732554245 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 266 1034, harmonic i)=7681806765327 :=
  append_harmonic 1002 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 1034 32=112201796167 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 266 1066, harmonic i)=7794008561494 :=
  append_harmonic 1034 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1066 32=99863392095 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 266 1098, harmonic i)=7893871953589 :=
  append_harmonic 1066 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1098 32=95781884211 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 266 1130, harmonic i)=7989653837800 :=
  append_harmonic 1098 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1130 32=93574867524 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 266 1162, harmonic i)=8083228705324 :=
  append_harmonic 1130 32 harmonicPrefix26 (by decide) part27

private theorem part28 : harmonicGroup 1162 32=91674720906 := by decide +kernel

private theorem harmonicPrefix28 : (∑ i∈Ico 266 1194, harmonic i)=8174903426230 :=
  append_harmonic 1162 32 harmonicPrefix27 (by decide) part28

private theorem part29 : harmonicGroup 1194 32=90019909401 := by decide +kernel

private theorem harmonicPrefix29 : (∑ i∈Ico 266 1226, harmonic i)=8264923335631 :=
  append_harmonic 1194 32 harmonicPrefix28 (by decide) part29

private theorem part30 : harmonicGroup 1226 32=88688485540 := by decide +kernel

private theorem harmonicPrefix30 : (∑ i∈Ico 266 1258, harmonic i)=8353611821171 :=
  append_harmonic 1226 32 harmonicPrefix29 (by decide) part30

private theorem part31 : harmonicGroup 1258 26=70564791751 := by decide +kernel

private theorem harmonicPrefix31 : (∑ i∈Ico 266 1284, harmonic i)=8424176612922 :=
  append_harmonic 1258 26 harmonicPrefix30 (by decide) part31

theorem harmonic_exact : (∑ i∈Ico 266 1284,harmonic i)=8424176612922 :=
  harmonicPrefix31

def spatialLimit (h : ℕ) : ℕ := if h<2645 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 2633≤ h) (last : h<2677) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 5218/scale:ℕ):ℤ) -
      ((8424176612922+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 1064 scale+127684381459 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H2633
