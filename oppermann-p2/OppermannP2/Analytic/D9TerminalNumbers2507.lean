import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput2507
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff1013
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 2507. -/

namespace OppermannP2.D9Terminal.H2507

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput2507

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff1013.output

private def lowerLane : ℕ := packedLowerTail% physical, 2126
private def topLane : ℕ := packedUpperTail% physical, 7011

def rough (h : ℕ) : ℕ := roughRead lowerLane 2126 h
def top (h : ℕ) : ℕ := topRead topLane 7011 h 4966 1221

theorem rough_checked {h : ℕ} (last : h<2548) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<2548) :
    (∑ i∈Ico 1221 1242,markedBitWords (expandQuarter physical) (offset h) 1013 4966 i) ≤ top h :=
  top_le (start:=7011) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal1013Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint1013
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-1013 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal1013Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 1013=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint1013

open Lean Elab Term in
elab "terminal1013Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper1013 : ℕ := terminal1013Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 1013 4966 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-253]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-253]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper1013⟩ 1013 4966 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper1013 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper1013⟩ 1013 4966 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 253 start,harmonic i)=a) (room : 253≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 253 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 253 32=822213768466 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 253 285, harmonic i)=822213768466 :=
  (harmonicGroup_eq 253 32).trans part0

private theorem part1 : harmonicGroup 285 32=717658252146 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 253 317, harmonic i)=1539872020612 :=
  append_harmonic 285 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 317 32=627697511034 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 253 349, harmonic i)=2167569531646 :=
  append_harmonic 317 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 349 32=553620149637 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 253 381, harmonic i)=2721189681283 :=
  append_harmonic 349 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 381 32=491643731298 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 253 413, harmonic i)=3212833412581 :=
  append_harmonic 381 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 413 32=440568301538 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 253 445, harmonic i)=3653401714119 :=
  append_harmonic 413 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 445 32=397849325950 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 253 477, harmonic i)=4051251040069 :=
  append_harmonic 445 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 477 32=361742953421 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 253 509, harmonic i)=4412993993490 :=
  append_harmonic 477 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 509 32=331322204749 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 253 541, harmonic i)=4744316198239 :=
  append_harmonic 509 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 541 32=305965948379 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 253 573, harmonic i)=5050282146618 :=
  append_harmonic 541 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 573 32=285317917904 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 253 605, harmonic i)=5335600064522 :=
  append_harmonic 573 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 605 32=269169960698 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 253 637, harmonic i)=5604770025220 :=
  append_harmonic 605 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 637 32=256142039850 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 253 669, harmonic i)=5860912065070 :=
  append_harmonic 637 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 669 32=244058672770 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 253 701, harmonic i)=6104970737840 :=
  append_harmonic 669 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 701 32=229296508592 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 253 733, harmonic i)=6334267246432 :=
  append_harmonic 701 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 733 32=214479627631 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 253 765, harmonic i)=6548746874063 :=
  append_harmonic 733 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 765 32=200469254046 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 253 797, harmonic i)=6749216128109 :=
  append_harmonic 765 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 797 32=187118687597 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 253 829, harmonic i)=6936334815706 :=
  append_harmonic 797 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 829 32=174273069960 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 253 861, harmonic i)=7110607885666 :=
  append_harmonic 829 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 861 32=161933138246 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 253 893, harmonic i)=7272541023912 :=
  append_harmonic 861 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 893 32=154218602874 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 253 925, harmonic i)=7426759626786 :=
  append_harmonic 893 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 925 32=145321125916 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 253 957, harmonic i)=7572080752702 :=
  append_harmonic 925 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 957 32=130299510353 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 253 989, harmonic i)=7702380263055 :=
  append_harmonic 957 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 989 32=115370073713 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 253 1021, harmonic i)=7817750336768 :=
  append_harmonic 989 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 1021 32=103386993783 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 253 1053, harmonic i)=7921137330551 :=
  append_harmonic 1021 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1053 32=100083692367 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 253 1085, harmonic i)=8021221022918 :=
  append_harmonic 1053 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1085 32=97727844316 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 253 1117, harmonic i)=8118948867234 :=
  append_harmonic 1085 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1117 32=95755085306 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 253 1149, harmonic i)=8214703952540 :=
  append_harmonic 1117 32 harmonicPrefix26 (by decide) part27

private theorem part28 : harmonicGroup 1149 32=94034771375 := by decide +kernel

private theorem harmonicPrefix28 : (∑ i∈Ico 253 1181, harmonic i)=8308738723915 :=
  append_harmonic 1149 32 harmonicPrefix27 (by decide) part28

private theorem part29 : harmonicGroup 1181 32=92355799698 := by decide +kernel

private theorem harmonicPrefix29 : (∑ i∈Ico 253 1213, harmonic i)=8401094523613 :=
  append_harmonic 1181 32 harmonicPrefix28 (by decide) part29

private theorem part30 : harmonicGroup 1213 8=22553137362 := by decide +kernel

private theorem harmonicPrefix30 : (∑ i∈Ico 253 1221, harmonic i)=8423647660975 :=
  append_harmonic 1213 8 harmonicPrefix29 (by decide) part30

theorem harmonic_exact : (∑ i∈Ico 253 1221,harmonic i)=8423647660975 :=
  harmonicPrefix30

def spatialLimit (h : ℕ) : ℕ := if h<2519 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 2507≤ h) (last : h<2548) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 4966/scale:ℕ):ℤ) -
      ((8423647660975+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 1013 scale+128678679880 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H2507
