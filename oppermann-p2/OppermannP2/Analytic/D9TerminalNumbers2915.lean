import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput2915
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff1178
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 2915. -/

namespace OppermannP2.D9Terminal.H2915

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput2915

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff1178.output

private def lowerLane : ℕ := packedLowerTail% physical, 1290
private def topLane : ℕ := packedUpperTail% physical, 6991

def rough (h : ℕ) : ℕ := roughRead lowerLane 1290 h
def top (h : ℕ) : ℕ := topRead topLane 6991 h 5782 1425

theorem rough_checked {h : ℕ} (last : h<2966) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<2966) :
    (∑ i∈Ico 1425 1446,markedBitWords (expandQuarter physical) (offset h) 1178 5782 i) ≤ top h :=
  top_le (start:=6991) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal1178Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint1178
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-1178 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal1178Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 1178=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint1178

open Lean Elab Term in
elab "terminal1178Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper1178 : ℕ := terminal1178Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 1178 5782 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-294]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-294]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper1178⟩ 1178 5782 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper1178 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper1178⟩ 1178 5782 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 294 start,harmonic i)=a) (room : 294≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 294 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 294 32=709020060534 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 294 326, harmonic i)=709020060534 :=
  (harmonicGroup_eq 294 32).trans part0

private theorem part1 : harmonicGroup 326 32=635887918877 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 294 358, harmonic i)=1344907979411 :=
  append_harmonic 326 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 358 32=565412256271 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 294 390, harmonic i)=1910320235682 :=
  append_harmonic 358 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 390 32=506115424903 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 294 422, harmonic i)=2416435660585 :=
  append_harmonic 390 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 422 32=455543921433 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 294 454, harmonic i)=2871979582018 :=
  append_harmonic 422 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 454 32=412060797631 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 294 486, harmonic i)=3284040379649 :=
  append_harmonic 454 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 486 32=375374829561 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 294 518, harmonic i)=3659415209210 :=
  append_harmonic 486 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 518 32=343820968661 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 294 550, harmonic i)=4003236177871 :=
  append_harmonic 518 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 550 32=316500835185 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 294 582, harmonic i)=4319737013056 :=
  append_harmonic 550 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 582 32=292868005673 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 294 614, harmonic i)=4612605018729 :=
  append_harmonic 582 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 614 32=272562153988 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 294 646, harmonic i)=4885167172717 :=
  append_harmonic 614 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 646 32=255309308263 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 294 678, harmonic i)=5140476480980 :=
  append_harmonic 646 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 678 32=240954441238 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 294 710, harmonic i)=5381430922218 :=
  append_harmonic 678 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 710 32=229451294644 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 294 742, harmonic i)=5610882216862 :=
  append_harmonic 710 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 742 32=219899617210 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 294 774, harmonic i)=5830781834072 :=
  append_harmonic 742 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 774 32=211115343094 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 294 806, harmonic i)=6041897177166 :=
  append_harmonic 774 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 806 32=200786068185 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 294 838, harmonic i)=6242683245351 :=
  append_harmonic 806 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 838 32=189586705841 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 294 870, harmonic i)=6432269951192 :=
  append_harmonic 838 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 870 32=178969952990 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 294 902, harmonic i)=6611239904182 :=
  append_harmonic 870 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 902 32=168826396479 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 294 934, harmonic i)=6780066300661 :=
  append_harmonic 902 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 934 32=159071243807 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 294 966, harmonic i)=6939137544468 :=
  append_harmonic 934 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 966 32=149626213336 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 294 998, harmonic i)=7088763757804 :=
  append_harmonic 966 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 998 32=140459522400 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 294 1030, harmonic i)=7229223280204 :=
  append_harmonic 998 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 1030 32=133412005927 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 294 1062, harmonic i)=7362635286131 :=
  append_harmonic 1030 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 1062 32=129159979396 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 294 1094, harmonic i)=7491795265527 :=
  append_harmonic 1062 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1094 32=119442981449 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 294 1126, harmonic i)=7611238246976 :=
  append_harmonic 1094 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1126 32=108338332070 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 294 1158, harmonic i)=7719576579046 :=
  append_harmonic 1126 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1158 32=97378758419 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 294 1190, harmonic i)=7816955337465 :=
  append_harmonic 1158 32 harmonicPrefix26 (by decide) part27

private theorem part28 : harmonicGroup 1190 32=88441546536 := by decide +kernel

private theorem harmonicPrefix28 : (∑ i∈Ico 294 1222, harmonic i)=7905396884001 :=
  append_harmonic 1190 32 harmonicPrefix27 (by decide) part28

private theorem part29 : harmonicGroup 1222 32=85941205824 := by decide +kernel

private theorem harmonicPrefix29 : (∑ i∈Ico 294 1254, harmonic i)=7991338089825 :=
  append_harmonic 1222 32 harmonicPrefix28 (by decide) part29

private theorem part30 : harmonicGroup 1254 32=84172545812 := by decide +kernel

private theorem harmonicPrefix30 : (∑ i∈Ico 294 1286, harmonic i)=8075510635637 :=
  append_harmonic 1254 32 harmonicPrefix29 (by decide) part30

private theorem part31 : harmonicGroup 1286 32=82602111462 := by decide +kernel

private theorem harmonicPrefix31 : (∑ i∈Ico 294 1318, harmonic i)=8158112747099 :=
  append_harmonic 1286 32 harmonicPrefix30 (by decide) part31

private theorem part32 : harmonicGroup 1318 32=81217599149 := by decide +kernel

private theorem harmonicPrefix32 : (∑ i∈Ico 294 1350, harmonic i)=8239330346248 :=
  append_harmonic 1318 32 harmonicPrefix31 (by decide) part32

private theorem part33 : harmonicGroup 1350 32=80178430171 := by decide +kernel

private theorem harmonicPrefix33 : (∑ i∈Ico 294 1382, harmonic i)=8319508776419 :=
  append_harmonic 1350 32 harmonicPrefix32 (by decide) part33

private theorem part34 : harmonicGroup 1382 32=79159617666 := by decide +kernel

private theorem harmonicPrefix34 : (∑ i∈Ico 294 1414, harmonic i)=8398668394085 :=
  append_harmonic 1382 32 harmonicPrefix33 (by decide) part34

private theorem part35 : harmonicGroup 1414 11=26727049483 := by decide +kernel

private theorem harmonicPrefix35 : (∑ i∈Ico 294 1425, harmonic i)=8425395443568 :=
  append_harmonic 1414 11 harmonicPrefix34 (by decide) part35

theorem harmonic_exact : (∑ i∈Ico 294 1425,harmonic i)=8425395443568 :=
  harmonicPrefix35

def spatialLimit (h : ℕ) : ℕ := if h<2927 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 2915≤ h) (last : h<2966) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 5782/scale:ℕ):ℤ) -
      ((8425395443568+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 1178 scale+126446588570 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H2915
