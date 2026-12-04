import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput3555
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff1436
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 3555. -/

namespace OppermannP2.D9Terminal.H3555

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput3555

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff1436.output

private def lowerLane : ℕ := packedLowerTail% physical, 44
private def topLane : ℕ := packedUpperTail% physical, 7025

def rough (h : ℕ) : ℕ := roughRead lowerLane 44 h
def top (h : ℕ) : ℕ := topRead topLane 7025 h 7062 1745

theorem rough_checked {h : ℕ} (last : h<3589) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<3589) :
    (∑ i∈Ico 1745 1766,markedBitWords (expandQuarter physical) (offset h) 1436 7062 i) ≤ top h :=
  top_le (start:=7025) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal1436Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint1436
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-1436 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal1436Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 1436=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint1436

open Lean Elab Term in
elab "terminal1436Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper1436 : ℕ := terminal1436Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 1436 7062 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-359]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-359]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper1436⟩ 1436 7062 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper1436 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper1436⟩ 1436 7062 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 359 start,harmonic i)=a) (room : 359≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 359 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 359 32=597123247512 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 359 391, harmonic i)=597123247512 :=
  (harmonicGroup_eq 359 32).trans part0

private theorem part1 : harmonicGroup 391 32=538030988940 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 359 423, harmonic i)=1135154236452 :=
  append_harmonic 391 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 423 32=487595206398 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 359 455, harmonic i)=1622749442850 :=
  append_harmonic 423 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 455 32=444045865946 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 359 487, harmonic i)=2066795308796 :=
  append_harmonic 455 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 487 32=406058497799 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 359 519, harmonic i)=2472853806595 :=
  append_harmonic 487 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 519 32=372659371768 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 359 551, harmonic i)=2845513178363 :=
  append_harmonic 519 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 551 32=343075744781 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 359 583, harmonic i)=3188588923144 :=
  append_harmonic 551 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 583 32=317302624327 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 359 615, harmonic i)=3505891547471 :=
  append_harmonic 583 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 615 32=294699666803 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 359 647, harmonic i)=3800591214274 :=
  append_harmonic 615 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 647 32=274610760591 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 359 679, harmonic i)=4075201974865 :=
  append_harmonic 647 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 679 32=256744794658 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 359 711, harmonic i)=4331946769523 :=
  append_harmonic 679 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 711 32=240867288347 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 359 743, harmonic i)=4572814057870 :=
  append_harmonic 711 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 743 32=226827807661 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 359 775, harmonic i)=4799641865531 :=
  append_harmonic 743 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 775 32=214473159935 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 359 807, harmonic i)=5014115025466 :=
  append_harmonic 775 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 807 32=203745029849 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 359 839, harmonic i)=5217860055315 :=
  append_harmonic 807 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 839 32=194581067800 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 359 871, harmonic i)=5412441123115 :=
  append_harmonic 839 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 871 32=186969575416 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 359 903, harmonic i)=5599410698531 :=
  append_harmonic 871 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 903 32=180499365201 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 359 935, harmonic i)=5779910063732 :=
  append_harmonic 903 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 935 32=174527043071 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 359 967, harmonic i)=5954437106803 :=
  append_harmonic 935 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 967 32=168513699411 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 359 999, harmonic i)=6122950806214 :=
  append_harmonic 967 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 999 32=160979989013 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 359 1031, harmonic i)=6283930795227 :=
  append_harmonic 999 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 1031 32=153600633253 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 359 1063, harmonic i)=6437531428480 :=
  append_harmonic 1031 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 1063 32=146490055457 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 359 1095, harmonic i)=6584021483937 :=
  append_harmonic 1063 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 1095 32=139678147891 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 359 1127, harmonic i)=6723699631828 :=
  append_harmonic 1095 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 1127 32=133083007734 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 359 1159, harmonic i)=6856782639562 :=
  append_harmonic 1127 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1159 32=126662462997 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 359 1191, harmonic i)=6983445102559 :=
  append_harmonic 1159 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1191 32=120410568023 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 359 1223, harmonic i)=7103855670582 :=
  append_harmonic 1191 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1223 32=114306346350 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 359 1255, harmonic i)=7218162016932 :=
  append_harmonic 1223 32 harmonicPrefix26 (by decide) part27

private theorem part28 : harmonicGroup 1255 32=109257860578 := by decide +kernel

private theorem harmonicPrefix28 : (∑ i∈Ico 359 1287, harmonic i)=7327419877510 :=
  append_harmonic 1255 32 harmonicPrefix27 (by decide) part28

private theorem part29 : harmonicGroup 1287 32=106584432572 := by decide +kernel

private theorem harmonicPrefix29 : (∑ i∈Ico 359 1319, harmonic i)=7434004310082 :=
  append_harmonic 1287 32 harmonicPrefix28 (by decide) part29

private theorem part30 : harmonicGroup 1319 32=102143983916 := by decide +kernel

private theorem harmonicPrefix30 : (∑ i∈Ico 359 1351, harmonic i)=7536148293998 :=
  append_harmonic 1319 32 harmonicPrefix29 (by decide) part30

private theorem part31 : harmonicGroup 1351 32=94713523462 := by decide +kernel

private theorem harmonicPrefix31 : (∑ i∈Ico 359 1383, harmonic i)=7630861817460 :=
  append_harmonic 1351 32 harmonicPrefix30 (by decide) part31

private theorem part32 : harmonicGroup 1383 32=87340164711 := by decide +kernel

private theorem harmonicPrefix32 : (∑ i∈Ico 359 1415, harmonic i)=7718201982171 :=
  append_harmonic 1383 32 harmonicPrefix31 (by decide) part32

private theorem part33 : harmonicGroup 1415 32=80023189102 := by decide +kernel

private theorem harmonicPrefix33 : (∑ i∈Ico 359 1447, harmonic i)=7798225171273 :=
  append_harmonic 1415 32 harmonicPrefix32 (by decide) part33

private theorem part34 : harmonicGroup 1447 32=73160882010 := by decide +kernel

private theorem harmonicPrefix34 : (∑ i∈Ico 359 1479, harmonic i)=7871386053283 :=
  append_harmonic 1447 32 harmonicPrefix33 (by decide) part34

private theorem part35 : harmonicGroup 1479 32=70592329997 := by decide +kernel

private theorem harmonicPrefix35 : (∑ i∈Ico 359 1511, harmonic i)=7941978383280 :=
  append_harmonic 1479 32 harmonicPrefix34 (by decide) part35

private theorem part36 : harmonicGroup 1511 32=69337760876 := by decide +kernel

private theorem harmonicPrefix36 : (∑ i∈Ico 359 1543, harmonic i)=8011316144156 :=
  append_harmonic 1511 32 harmonicPrefix35 (by decide) part36

private theorem part37 : harmonicGroup 1543 32=68184704712 := by decide +kernel

private theorem harmonicPrefix37 : (∑ i∈Ico 359 1575, harmonic i)=8079500848868 :=
  append_harmonic 1543 32 harmonicPrefix36 (by decide) part37

private theorem part38 : harmonicGroup 1575 32=67133033127 := by decide +kernel

private theorem harmonicPrefix38 : (∑ i∈Ico 359 1607, harmonic i)=8146633881995 :=
  append_harmonic 1575 32 harmonicPrefix37 (by decide) part38

private theorem part39 : harmonicGroup 1607 32=66211638806 := by decide +kernel

private theorem harmonicPrefix39 : (∑ i∈Ico 359 1639, harmonic i)=8212845520801 :=
  append_harmonic 1607 32 harmonicPrefix38 (by decide) part39

private theorem part40 : harmonicGroup 1639 32=65458678236 := by decide +kernel

private theorem harmonicPrefix40 : (∑ i∈Ico 359 1671, harmonic i)=8278304199037 :=
  append_harmonic 1639 32 harmonicPrefix39 (by decide) part40

private theorem part41 : harmonicGroup 1671 32=64925564631 := by decide +kernel

private theorem harmonicPrefix41 : (∑ i∈Ico 359 1703, harmonic i)=8343229763668 :=
  append_harmonic 1671 32 harmonicPrefix40 (by decide) part41

private theorem part42 : harmonicGroup 1703 32=64507798027 := by decide +kernel

private theorem harmonicPrefix42 : (∑ i∈Ico 359 1735, harmonic i)=8407737561695 :=
  append_harmonic 1703 32 harmonicPrefix41 (by decide) part42

private theorem part43 : harmonicGroup 1735 10=19920083861 := by decide +kernel

private theorem harmonicPrefix43 : (∑ i∈Ico 359 1745, harmonic i)=8427657645556 :=
  append_harmonic 1735 10 harmonicPrefix42 (by decide) part43

theorem harmonic_exact : (∑ i∈Ico 359 1745,harmonic i)=8427657645556 :=
  harmonicPrefix43

def spatialLimit (h : ℕ) : ℕ := if h<3567 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 3555≤ h) (last : h<3589) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 7062/scale:ℕ):ℤ) -
      ((8427657645556+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 1436 scale+82124427595 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H3555
