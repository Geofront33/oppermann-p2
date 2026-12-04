import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput3303
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff1334
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 3303. -/

namespace OppermannP2.D9Terminal.H3303

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput3303

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff1334.output

private def lowerLane : ℕ := packedLowerTail% physical, 494
private def topLane : ℕ := packedUpperTail% physical, 6971

def rough (h : ℕ) : ℕ := roughRead lowerLane 494 h
def top (h : ℕ) : ℕ := topRead topLane 6971 h 6558 1619

theorem rough_checked {h : ℕ} (last : h<3364) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<3364) :
    (∑ i∈Ico 1619 1640,markedBitWords (expandQuarter physical) (offset h) 1334 6558 i) ≤ top h :=
  top_le (start:=6971) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal1334Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint1334
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-1334 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal1334Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 1334=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint1334

open Lean Elab Term in
elab "terminal1334Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper1334 : ℕ := terminal1334Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 1334 6558 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-333]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-333]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper1334⟩ 1334 6558 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper1334 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper1334⟩ 1334 6558 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 333 start,harmonic i)=a) (room : 333≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 333 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 333 32=630772884994 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 333 365, harmonic i)=630772884994 :=
  (harmonicGroup_eq 333 32).trans part0

private theorem part1 : harmonicGroup 365 32=573524389610 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 333 397, harmonic i)=1204297274604 :=
  append_harmonic 365 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 397 32=516248412869 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 333 429, harmonic i)=1720545687473 :=
  append_harmonic 397 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 429 32=467256348396 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 333 461, harmonic i)=2187802035869 :=
  append_harmonic 429 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 461 32=424879235598 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 333 493, harmonic i)=2612681271467 :=
  append_harmonic 461 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 493 32=387862902393 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 333 525, harmonic i)=3000544173860 :=
  append_harmonic 493 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 525 32=355505253412 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 333 557, harmonic i)=3356049427272 :=
  append_harmonic 525 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 557 32=327725971239 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 333 589, harmonic i)=3683775398511 :=
  append_harmonic 557 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 589 32=303318411386 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 333 621, harmonic i)=3987093809897 :=
  append_harmonic 589 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 621 32=281809550836 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 333 653, harmonic i)=4268903360733 :=
  append_harmonic 621 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 653 32=262884599009 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 333 685, harmonic i)=4531787959742 :=
  append_harmonic 653 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 685 32=246256092593 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 333 717, harmonic i)=4778044052335 :=
  append_harmonic 685 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 717 32=231800056070 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 333 749, harmonic i)=5009844108405 :=
  append_harmonic 717 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 749 32=219338789063 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 333 781, harmonic i)=5229182897468 :=
  append_harmonic 749 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 781 32=208852268382 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 333 813, harmonic i)=5438035165850 :=
  append_harmonic 781 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 813 32=200288528701 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 333 845, harmonic i)=5638323694551 :=
  append_harmonic 813 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 845 32=192965475216 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 333 877, harmonic i)=5831289169767 :=
  append_harmonic 845 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 877 32=186127256456 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 333 909, harmonic i)=6017416426223 :=
  append_harmonic 877 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 909 32=178472665051 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 333 941, harmonic i)=6195889091274 :=
  append_harmonic 909 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 941 32=169676560243 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 333 973, harmonic i)=6365565651517 :=
  append_harmonic 941 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 973 32=161288084330 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 333 1005, harmonic i)=6526853735847 :=
  append_harmonic 973 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 1005 32=153247655600 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 333 1037, harmonic i)=6680101391447 :=
  append_harmonic 1005 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 1037 32=145501110110 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 333 1069, harmonic i)=6825602501557 :=
  append_harmonic 1037 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 1069 32=138009254967 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 333 1101, harmonic i)=6963611756524 :=
  append_harmonic 1069 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 1101 32=130729320420 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 333 1133, harmonic i)=7094341076944 :=
  append_harmonic 1101 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1133 32=123637308148 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 333 1165, harmonic i)=7217978385092 :=
  append_harmonic 1133 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1165 32=117773636393 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 333 1197, harmonic i)=7335752021485 :=
  append_harmonic 1165 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1197 32=114704674843 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 333 1229, harmonic i)=7450456696328 :=
  append_harmonic 1197 32 harmonicPrefix26 (by decide) part27

private theorem part28 : harmonicGroup 1229 32=108708118940 := by decide +kernel

private theorem harmonicPrefix28 : (∑ i∈Ico 333 1261, harmonic i)=7559164815268 :=
  append_harmonic 1229 32 harmonicPrefix27 (by decide) part28

private theorem part29 : harmonicGroup 1261 32=100072107763 := by decide +kernel

private theorem harmonicPrefix29 : (∑ i∈Ico 333 1293, harmonic i)=7659236923031 :=
  append_harmonic 1261 32 harmonicPrefix28 (by decide) part29

private theorem part30 : harmonicGroup 1293 32=91536336763 := by decide +kernel

private theorem harmonicPrefix30 : (∑ i∈Ico 333 1325, harmonic i)=7750773259794 :=
  append_harmonic 1293 32 harmonicPrefix29 (by decide) part30

private theorem part31 : harmonicGroup 1325 32=83060104047 := by decide +kernel

private theorem harmonicPrefix31 : (∑ i∈Ico 333 1357, harmonic i)=7833833363841 :=
  append_harmonic 1325 32 harmonicPrefix30 (by decide) part31

private theorem part32 : harmonicGroup 1357 32=77045974509 := by decide +kernel

private theorem harmonicPrefix32 : (∑ i∈Ico 333 1389, harmonic i)=7910879338350 :=
  append_harmonic 1357 32 harmonicPrefix31 (by decide) part32

private theorem part33 : harmonicGroup 1389 32=75394519390 := by decide +kernel

private theorem harmonicPrefix33 : (∑ i∈Ico 333 1421, harmonic i)=7986273857740 :=
  append_harmonic 1389 32 harmonicPrefix32 (by decide) part33

private theorem part34 : harmonicGroup 1421 32=74008532504 := by decide +kernel

private theorem harmonicPrefix34 : (∑ i∈Ico 333 1453, harmonic i)=8060282390244 :=
  append_harmonic 1421 32 harmonicPrefix33 (by decide) part34

private theorem part35 : harmonicGroup 1453 32=72758762198 := by decide +kernel

private theorem harmonicPrefix35 : (∑ i∈Ico 333 1485, harmonic i)=8133041152442 :=
  append_harmonic 1453 32 harmonicPrefix34 (by decide) part35

private theorem part36 : harmonicGroup 1485 32=71661567146 := by decide +kernel

private theorem harmonicPrefix36 : (∑ i∈Ico 333 1517, harmonic i)=8204702719588 :=
  append_harmonic 1485 32 harmonicPrefix35 (by decide) part36

private theorem part37 : harmonicGroup 1517 32=70727580364 := by decide +kernel

private theorem harmonicPrefix37 : (∑ i∈Ico 333 1549, harmonic i)=8275430299952 :=
  append_harmonic 1517 32 harmonicPrefix36 (by decide) part37

private theorem part38 : harmonicGroup 1549 32=70104256039 := by decide +kernel

private theorem harmonicPrefix38 : (∑ i∈Ico 333 1581, harmonic i)=8345534555991 :=
  append_harmonic 1549 32 harmonicPrefix37 (by decide) part38

private theorem part39 : harmonicGroup 1581 32=69299889430 := by decide +kernel

private theorem harmonicPrefix39 : (∑ i∈Ico 333 1613, harmonic i)=8414834445421 :=
  append_harmonic 1581 32 harmonicPrefix38 (by decide) part39

private theorem part40 : harmonicGroup 1613 6=12831345541 := by decide +kernel

private theorem harmonicPrefix40 : (∑ i∈Ico 333 1619, harmonic i)=8427665790962 :=
  append_harmonic 1613 6 harmonicPrefix39 (by decide) part40

theorem harmonic_exact : (∑ i∈Ico 333 1619,harmonic i)=8427665790962 :=
  harmonicPrefix40

def spatialLimit (h : ℕ) : ℕ := if h<3315 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 3303≤ h) (last : h<3364) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 6558/scale:ℕ):ℤ) -
      ((8427665790962+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 1334 scale+123299967679 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H3303
