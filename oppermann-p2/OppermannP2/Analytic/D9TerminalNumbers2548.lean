import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput2548
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff1029
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 2548. -/

namespace OppermannP2.D9Terminal.H2548

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput2548

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff1029.output

private def lowerLane : ℕ := packedLowerTail% physical, 2042
private def topLane : ℕ := packedUpperTail% physical, 7007

def rough (h : ℕ) : ℕ := roughRead lowerLane 2042 h
def top (h : ℕ) : ℕ := topRead topLane 7007 h 5048 1241

theorem rough_checked {h : ℕ} (last : h<2590) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<2590) :
    (∑ i∈Ico 1241 1262,markedBitWords (expandQuarter physical) (offset h) 1029 5048 i) ≤ top h :=
  top_le (start:=7007) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal1029Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint1029
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-1029 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal1029Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 1029=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint1029

open Lean Elab Term in
elab "terminal1029Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper1029 : ℕ := terminal1029Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 1029 5048 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-257]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-257]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper1029⟩ 1029 5048 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper1029 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper1029⟩ 1029 5048 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 257 start,harmonic i)=a) (room : 257≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 257 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 257 32=810424817792 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 257 289, harmonic i)=810424817792 :=
  (harmonicGroup_eq 257 32).trans part0

private theorem part1 : harmonicGroup 289 32=708828627343 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 257 321, harmonic i)=1519253445135 :=
  append_harmonic 289 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 321 32=621104576413 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 257 353, harmonic i)=2140358021548 :=
  append_harmonic 321 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 353 32=548701761527 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 257 385, harmonic i)=2689059783075 :=
  append_harmonic 353 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 385 32=487988287966 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 257 417, harmonic i)=3177048071041 :=
  append_harmonic 385 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 417 32=437674023963 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 257 449, harmonic i)=3614722095004 :=
  append_harmonic 417 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 449 32=395589730730 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 257 481, harmonic i)=4010311825734 :=
  append_harmonic 449 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 481 32=359925780498 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 257 513, harmonic i)=4370237606232 :=
  append_harmonic 481 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 513 32=329775911705 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 257 545, harmonic i)=4700013517937 :=
  append_harmonic 513 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 545 32=304506114012 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 257 577, harmonic i)=5004519631949 :=
  append_harmonic 545 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 577 32=283728516072 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 257 609, harmonic i)=5288248148021 :=
  append_harmonic 577 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 609 32=267265370785 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 257 641, harmonic i)=5555513518806 :=
  append_harmonic 609 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 641 32=254306881380 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 257 673, harmonic i)=5809820400186 :=
  append_harmonic 641 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 673 32=242636797155 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 257 705, harmonic i)=6052457197341 :=
  append_harmonic 673 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 705 32=229003457973 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 257 737, harmonic i)=6281460655314 :=
  append_harmonic 705 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 737 32=214468276462 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 257 769, harmonic i)=6495928931776 :=
  append_harmonic 737 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 769 32=200697988389 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 257 801, harmonic i)=6696626920165 :=
  append_harmonic 769 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 801 32=187632451986 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 257 833, harmonic i)=6884259372151 :=
  append_harmonic 801 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 833 32=175082820504 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 257 865, harmonic i)=7059342192655 :=
  append_harmonic 833 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 865 32=162959124374 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 257 897, harmonic i)=7222301317029 :=
  append_harmonic 865 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 897 32=153300359621 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 257 929, harmonic i)=7375601676650 :=
  append_harmonic 897 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 929 32=147090893594 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 257 961, harmonic i)=7522692570244 :=
  append_harmonic 929 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 961 32=133637231522 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 257 993, harmonic i)=7656329801766 :=
  append_harmonic 961 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 993 32=119101902257 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 257 1025, harmonic i)=7775431704023 :=
  append_harmonic 993 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 1025 32=105102032237 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 257 1057, harmonic i)=7880533736260 :=
  append_harmonic 1025 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1057 32=99408708521 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 257 1089, harmonic i)=7979942444781 :=
  append_harmonic 1057 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1089 32=97029366473 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 257 1121, harmonic i)=8076971811254 :=
  append_harmonic 1089 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1121 32=94959991873 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 257 1153, harmonic i)=8171931803127 :=
  append_harmonic 1121 32 harmonicPrefix26 (by decide) part27

private theorem part28 : harmonicGroup 1153 32=93139210876 := by decide +kernel

private theorem harmonicPrefix28 : (∑ i∈Ico 257 1185, harmonic i)=8265071014003 :=
  append_harmonic 1153 32 harmonicPrefix27 (by decide) part28

private theorem part29 : harmonicGroup 1185 32=91689403855 := by decide +kernel

private theorem harmonicPrefix29 : (∑ i∈Ico 257 1217, harmonic i)=8356760417858 :=
  append_harmonic 1185 32 harmonicPrefix28 (by decide) part29

private theorem part30 : harmonicGroup 1217 24=67263742556 := by decide +kernel

private theorem harmonicPrefix30 : (∑ i∈Ico 257 1241, harmonic i)=8424024160414 :=
  append_harmonic 1217 24 harmonicPrefix29 (by decide) part30

theorem harmonic_exact : (∑ i∈Ico 257 1241,harmonic i)=8424024160414 :=
  harmonicPrefix30

def spatialLimit (h : ℕ) : ℕ := if h<2560 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 2548≤ h) (last : h<2590) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 5048/scale:ℕ):ℤ) -
      ((8424024160414+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 1029 scale+129352242447 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H2548
