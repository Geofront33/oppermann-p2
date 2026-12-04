import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput3243
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff1310
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 3243. -/

namespace OppermannP2.D9Terminal.H3243

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput3243

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff1310.output

private def lowerLane : ℕ := packedLowerTail% physical, 616
private def topLane : ℕ := packedUpperTail% physical, 6973

def rough (h : ℕ) : ℕ := roughRead lowerLane 616 h
def top (h : ℕ) : ℕ := topRead topLane 6973 h 6438 1589

theorem rough_checked {h : ℕ} (last : h<3303) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<3303) :
    (∑ i∈Ico 1589 1610,markedBitWords (expandQuarter physical) (offset h) 1310 6438 i) ≤ top h :=
  top_le (start:=6973) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal1310Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint1310
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-1310 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal1310Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 1310=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint1310

open Lean Elab Term in
elab "terminal1310Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper1310 : ℕ := terminal1310Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 1310 6438 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-327]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-327]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper1310⟩ 1310 6438 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper1310 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper1310⟩ 1310 6438 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 327 start,harmonic i)=a) (room : 327≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 327 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 327 32=641647081744 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 327 359, harmonic i)=641647081744 :=
  (harmonicGroup_eq 327 32).trans part0

private theorem part1 : harmonicGroup 359 32=582310524076 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 327 391, harmonic i)=1223957605820 :=
  append_harmonic 359 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 391 32=523258607625 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 327 423, harmonic i)=1747216213445 :=
  append_harmonic 391 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 423 32=472864935376 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 327 455, harmonic i)=2220081148821 :=
  append_harmonic 423 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 455 32=429361385639 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 327 487, harmonic i)=2649442534460 :=
  append_harmonic 455 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 487 32=391412652890 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 327 519, harmonic i)=3040855187350 :=
  append_harmonic 487 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 519 32=358429291195 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 327 551, harmonic i)=3399284478545 :=
  append_harmonic 519 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 551 32=330133310177 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 327 583, harmonic i)=3729417788722 :=
  append_harmonic 551 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 583 32=305301119750 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 327 615, harmonic i)=4034718908472 :=
  append_harmonic 583 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 615 32=283459363180 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 327 647, harmonic i)=4318178271652 :=
  append_harmonic 615 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 647 32=264302895510 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 327 679, harmonic i)=4582481167162 :=
  append_harmonic 647 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 679 32=247533248466 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 327 711, harmonic i)=4830014415628 :=
  append_harmonic 679 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 711 32=233015789729 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 327 743, harmonic i)=5063030205357 :=
  append_harmonic 711 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 743 32=220608189232 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 327 775, harmonic i)=5283638394589 :=
  append_harmonic 743 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 775 32=210289237059 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 327 807, harmonic i)=5493927631648 :=
  append_harmonic 775 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 807 32=201884666129 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 327 839, harmonic i)=5695812297777 :=
  append_harmonic 807 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 839 32=194438027725 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 327 871, harmonic i)=5890250325502 :=
  append_harmonic 839 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 871 32=187406155272 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 327 903, harmonic i)=6077656480774 :=
  append_harmonic 871 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 903 32=178730108834 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 327 935, harmonic i)=6256386589608 :=
  append_harmonic 903 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 935 32=169754633792 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 327 967, harmonic i)=6426141223400 :=
  append_harmonic 935 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 967 32=161188863170 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 327 999, harmonic i)=6587330086570 :=
  append_harmonic 967 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 999 32=152983123200 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 327 1031, harmonic i)=6740313209770 :=
  append_harmonic 999 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 1031 32=145044092888 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 327 1063, harmonic i)=6885357302658 :=
  append_harmonic 1031 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 1063 32=137378816331 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 327 1095, harmonic i)=7022736118989 :=
  append_harmonic 1063 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 1095 32=129906799712 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 327 1127, harmonic i)=7152642918701 :=
  append_harmonic 1095 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1127 32=122708940287 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 327 1159, harmonic i)=7275351858988 :=
  append_harmonic 1127 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1159 32=118431736193 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 327 1191, harmonic i)=7393783595181 :=
  append_harmonic 1159 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1191 32=114478458172 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 327 1223, harmonic i)=7508262053353 :=
  append_harmonic 1191 32 harmonicPrefix26 (by decide) part27

private theorem part28 : harmonicGroup 1223 32=106092699099 := by decide +kernel

private theorem harmonicPrefix28 : (∑ i∈Ico 327 1255, harmonic i)=7614354752452 :=
  append_harmonic 1223 32 harmonicPrefix27 (by decide) part28

private theorem part29 : harmonicGroup 1255 32=97190205778 := by decide +kernel

private theorem harmonicPrefix29 : (∑ i∈Ico 327 1287, harmonic i)=7711544958230 :=
  append_harmonic 1255 32 harmonicPrefix28 (by decide) part29

private theorem part30 : harmonicGroup 1287 32=88367044626 := by decide +kernel

private theorem harmonicPrefix30 : (∑ i∈Ico 327 1319, harmonic i)=7799912002856 :=
  append_harmonic 1287 32 harmonicPrefix29 (by decide) part30

private theorem part31 : harmonicGroup 1319 32=80262840875 := by decide +kernel

private theorem harmonicPrefix31 : (∑ i∈Ico 327 1351, harmonic i)=7880174843731 :=
  append_harmonic 1319 32 harmonicPrefix30 (by decide) part31

private theorem part32 : harmonicGroup 1351 32=77447941069 := by decide +kernel

private theorem harmonicPrefix32 : (∑ i∈Ico 327 1383, harmonic i)=7957622784800 :=
  append_harmonic 1351 32 harmonicPrefix31 (by decide) part32

private theorem part33 : harmonicGroup 1383 32=75968397603 := by decide +kernel

private theorem harmonicPrefix33 : (∑ i∈Ico 327 1415, harmonic i)=8033591182403 :=
  append_harmonic 1383 32 harmonicPrefix32 (by decide) part33

private theorem part34 : harmonicGroup 1415 32=74598177047 := by decide +kernel

private theorem harmonicPrefix34 : (∑ i∈Ico 327 1447, harmonic i)=8108189359450 :=
  append_harmonic 1415 32 harmonicPrefix33 (by decide) part34

private theorem part35 : harmonicGroup 1447 32=73405241750 := by decide +kernel

private theorem harmonicPrefix35 : (∑ i∈Ico 327 1479, harmonic i)=8181594601200 :=
  append_harmonic 1447 32 harmonicPrefix34 (by decide) part35

private theorem part36 : harmonicGroup 1479 32=72391193451 := by decide +kernel

private theorem harmonicPrefix36 : (∑ i∈Ico 327 1511, harmonic i)=8253985794651 :=
  append_harmonic 1479 32 harmonicPrefix35 (by decide) part36

private theorem part37 : harmonicGroup 1511 32=71598963213 := by decide +kernel

private theorem harmonicPrefix37 : (∑ i∈Ico 327 1543, harmonic i)=8325584757864 :=
  append_harmonic 1511 32 harmonicPrefix36 (by decide) part37

private theorem part38 : harmonicGroup 1543 32=70970471444 := by decide +kernel

private theorem harmonicPrefix38 : (∑ i∈Ico 327 1575, harmonic i)=8396555229308 :=
  append_harmonic 1543 32 harmonicPrefix37 (by decide) part38

private theorem part39 : harmonicGroup 1575 14=30542593782 := by decide +kernel

private theorem harmonicPrefix39 : (∑ i∈Ico 327 1589, harmonic i)=8427097823090 :=
  append_harmonic 1575 14 harmonicPrefix38 (by decide) part39

theorem harmonic_exact : (∑ i∈Ico 327 1589,harmonic i)=8427097823090 :=
  harmonicPrefix39

def spatialLimit (h : ℕ) : ℕ := if h<3255 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 3243≤ h) (last : h<3303) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 6438/scale:ℕ):ℤ) -
      ((8427097823090+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 1310 scale+123676236733 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H3243
