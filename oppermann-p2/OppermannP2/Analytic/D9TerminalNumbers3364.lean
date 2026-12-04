import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput3364
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff1359
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 3364. -/

namespace OppermannP2.D9Terminal.H3364

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput3364

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff1359.output

private def lowerLane : ℕ := packedLowerTail% physical, 368
private def topLane : ℕ := packedUpperTail% physical, 6965

def rough (h : ℕ) : ℕ := roughRead lowerLane 368 h
def top (h : ℕ) : ℕ := topRead topLane 6965 h 6680 1649

theorem rough_checked {h : ℕ} (last : h<3427) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<3427) :
    (∑ i∈Ico 1649 1670,markedBitWords (expandQuarter physical) (offset h) 1359 6680 i) ≤ top h :=
  top_le (start:=6965) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal1359Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint1359
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-1359 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal1359Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 1359=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint1359

open Lean Elab Term in
elab "terminal1359Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper1359 : ℕ := terminal1359Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 1359 6680 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-339]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-339]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper1359⟩ 1359 6680 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper1359 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper1359⟩ 1359 6680 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 339 start,harmonic i)=a) (room : 339≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 339 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 339 32=615127589371 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 339 371, harmonic i)=615127589371 :=
  (harmonicGroup_eq 339 32).trans part0

private theorem part1 : harmonicGroup 371 32=565080758396 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 339 403, harmonic i)=1180208347767 :=
  append_harmonic 371 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 403 32=509493362763 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 339 435, harmonic i)=1689701710530 :=
  append_harmonic 403 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 435 32=461844885506 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 339 467, harmonic i)=2151546596036 :=
  append_harmonic 435 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 467 32=420549450846 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 339 499, harmonic i)=2572096046882 :=
  append_harmonic 467 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 499 32=384421943377 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 339 531, harmonic i)=2956517990259 :=
  append_harmonic 499 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 531 32=352705294479 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 339 563, harmonic i)=3309223284738 :=
  append_harmonic 531 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 563 32=325403218475 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 339 595, harmonic i)=3634626503213 :=
  append_harmonic 563 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 595 32=301432966903 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 339 627, harmonic i)=3936059470116 :=
  append_harmonic 595 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 627 32=280253038583 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 339 659, harmonic i)=4216312508699 :=
  append_harmonic 627 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 659 32=261544433620 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 339 691, harmonic i)=4477856942319 :=
  append_harmonic 659 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 691 32=245094561767 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 339 723, harmonic i)=4722951504086 :=
  append_harmonic 691 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 723 32=230694158292 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 339 755, harmonic i)=4953645662378 :=
  append_harmonic 723 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 755 32=218221578635 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 339 787, harmonic i)=5171867241013 :=
  append_harmonic 755 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 787 32=207628751659 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 339 819, harmonic i)=5379495992672 :=
  append_harmonic 787 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 819 32=198867746379 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 339 851, harmonic i)=5578363739051 :=
  append_harmonic 819 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 851 32=191576241020 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 339 883, harmonic i)=5769939980071 :=
  append_harmonic 851 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 883 32=184851881051 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 339 915, harmonic i)=5954791861122 :=
  append_harmonic 883 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 915 32=178070759663 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 339 947, harmonic i)=6132862620785 :=
  append_harmonic 915 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 947 32=169639922640 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 339 979, harmonic i)=6302502543425 :=
  append_harmonic 947 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 979 32=161423452066 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 339 1011, harmonic i)=6463925995491 :=
  append_harmonic 979 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 1011 32=153537387683 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 339 1043, harmonic i)=6617463383174 :=
  append_harmonic 1011 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 1043 32=145958766524 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 339 1075, harmonic i)=6763422149698 :=
  append_harmonic 1043 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 1075 32=138638502977 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 339 1107, harmonic i)=6902060652675 :=
  append_harmonic 1075 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 1107 32=131536218229 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 339 1139, harmonic i)=7033596870904 :=
  append_harmonic 1107 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1139 32=124629444791 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 339 1171, harmonic i)=7158226315695 :=
  append_harmonic 1139 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1171 32=117963276249 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 339 1203, harmonic i)=7276189591944 :=
  append_harmonic 1171 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1203 32=113999543655 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 339 1235, harmonic i)=7390189135599 :=
  append_harmonic 1203 32 harmonicPrefix26 (by decide) part27

private theorem part28 : harmonicGroup 1235 32=110549986523 := by decide +kernel

private theorem harmonicPrefix28 : (∑ i∈Ico 339 1267, harmonic i)=7500739122122 :=
  append_harmonic 1235 32 harmonicPrefix27 (by decide) part28

private theorem part29 : harmonicGroup 1267 32=102885476338 := by decide +kernel

private theorem harmonicPrefix29 : (∑ i∈Ico 339 1299, harmonic i)=7603624598460 :=
  append_harmonic 1267 32 harmonicPrefix28 (by decide) part29

private theorem part30 : harmonicGroup 1299 32=94609998229 := by decide +kernel

private theorem harmonicPrefix30 : (∑ i∈Ico 339 1331, harmonic i)=7698234596689 :=
  append_harmonic 1299 32 harmonicPrefix29 (by decide) part30

private theorem part31 : harmonicGroup 1331 32=86390812443 := by decide +kernel

private theorem harmonicPrefix31 : (∑ i∈Ico 339 1363, harmonic i)=7784625409132 :=
  append_harmonic 1331 32 harmonicPrefix30 (by decide) part31

private theorem part32 : harmonicGroup 1363 32=78389194445 := by decide +kernel

private theorem harmonicPrefix32 : (∑ i∈Ico 339 1395, harmonic i)=7863014603577 :=
  append_harmonic 1363 32 harmonicPrefix31 (by decide) part32

private theorem part33 : harmonicGroup 1395 32=74937473121 := by decide +kernel

private theorem harmonicPrefix33 : (∑ i∈Ico 339 1427, harmonic i)=7937952076698 :=
  append_harmonic 1395 32 harmonicPrefix32 (by decide) part33

private theorem part34 : harmonicGroup 1427 32=73490996998 := by decide +kernel

private theorem harmonicPrefix34 : (∑ i∈Ico 339 1459, harmonic i)=8011443073696 :=
  append_harmonic 1427 32 harmonicPrefix33 (by decide) part34

private theorem part35 : harmonicGroup 1459 32=72193019821 := by decide +kernel

private theorem harmonicPrefix35 : (∑ i∈Ico 339 1491, harmonic i)=8083636093517 :=
  append_harmonic 1459 32 harmonicPrefix34 (by decide) part35

private theorem part36 : harmonicGroup 1491 32=71038958587 := by decide +kernel

private theorem harmonicPrefix36 : (∑ i∈Ico 339 1523, harmonic i)=8154675052104 :=
  append_harmonic 1491 32 harmonicPrefix35 (by decide) part36

private theorem part37 : harmonicGroup 1523 32=70008942550 := by decide +kernel

private theorem harmonicPrefix37 : (∑ i∈Ico 339 1555, harmonic i)=8224683994654 :=
  append_harmonic 1523 32 harmonicPrefix36 (by decide) part37

private theorem part38 : harmonicGroup 1555 32=69215216006 := by decide +kernel

private theorem harmonicPrefix38 : (∑ i∈Ico 339 1587, harmonic i)=8293899210660 :=
  append_harmonic 1555 32 harmonicPrefix37 (by decide) part38

private theorem part39 : harmonicGroup 1587 32=68630299324 := by decide +kernel

private theorem harmonicPrefix39 : (∑ i∈Ico 339 1619, harmonic i)=8362529509984 :=
  append_harmonic 1587 32 harmonicPrefix38 (by decide) part39

private theorem part40 : harmonicGroup 1619 30=63493097113 := by decide +kernel

private theorem harmonicPrefix40 : (∑ i∈Ico 339 1649, harmonic i)=8426022607097 :=
  append_harmonic 1619 30 harmonicPrefix39 (by decide) part40

theorem harmonic_exact : (∑ i∈Ico 339 1649,harmonic i)=8426022607097 :=
  harmonicPrefix40

def spatialLimit (h : ℕ) : ℕ := if h<3376 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 3364≤ h) (last : h<3427) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 6680/scale:ℕ):ℤ) -
      ((8426022607097+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 1359 scale+122137096301 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H3364
