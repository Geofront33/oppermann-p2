import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput3427
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff1385
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 3427. -/

namespace OppermannP2.D9Terminal.H3427

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput3427

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff1385.output

private def lowerLane : ℕ := packedLowerTail% physical, 240
private def topLane : ℕ := packedUpperTail% physical, 6965

def rough (h : ℕ) : ℕ := roughRead lowerLane 240 h
def top (h : ℕ) : ℕ := topRead topLane 6965 h 6806 1681

theorem rough_checked {h : ℕ} (last : h<3491) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<3491) :
    (∑ i∈Ico 1681 1702,markedBitWords (expandQuarter physical) (offset h) 1385 6806 i) ≤ top h :=
  top_le (start:=6965) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal1385Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint1385
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-1385 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal1385Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 1385=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint1385

open Lean Elab Term in
elab "terminal1385Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper1385 : ℕ := terminal1385Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 1385 6806 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-346]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-346]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper1385⟩ 1385 6806 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper1385 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper1385⟩ 1385 6806 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 346 start,harmonic i)=a) (room : 346≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 346 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 346 32=613302381853 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 346 378, harmonic i)=613302381853 :=
  (harmonicGroup_eq 346 32).trans part0

private theorem part1 : harmonicGroup 378 32=555166154126 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 346 410, harmonic i)=1168468535979 :=
  append_harmonic 378 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 410 32=501455466941 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 346 442, harmonic i)=1669924002920 :=
  append_harmonic 410 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 442 32=455304290064 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 346 474, harmonic i)=2125228292984 :=
  append_harmonic 442 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 474 32=415220402952 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 346 506, harmonic i)=2540448695936 :=
  append_harmonic 474 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 506 32=380085138727 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 346 538, harmonic i)=2920533834663 :=
  append_harmonic 506 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 538 32=349133450264 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 346 570, harmonic i)=3269667284927 :=
  append_harmonic 538 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 570 32=322412753976 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 346 602, harmonic i)=3592080038903 :=
  append_harmonic 570 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 602 32=298941960806 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 346 634, harmonic i)=3891021999709 :=
  append_harmonic 602 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 634 32=278165351618 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 346 666, harmonic i)=4169187351327 :=
  append_harmonic 634 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 666 32=259771290655 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 346 698, harmonic i)=4428958641982 :=
  append_harmonic 666 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 698 32=243530760090 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 346 730, harmonic i)=4672489402072 :=
  append_harmonic 698 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 730 32=229264900745 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 346 762, harmonic i)=4901754302817 :=
  append_harmonic 730 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 762 32=216857530355 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 346 794, harmonic i)=5118611833172 :=
  append_harmonic 762 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 794 32=206206948937 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 346 826, harmonic i)=5324818782109 :=
  append_harmonic 794 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 826 32=197327155868 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 346 858, harmonic i)=5522145937977 :=
  append_harmonic 826 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 858 32=189988336217 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 346 890, harmonic i)=5712134274194 :=
  append_harmonic 858 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 890 32=183388644150 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 346 922, harmonic i)=5895522918344 :=
  append_harmonic 890 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 922 32=177118407363 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 346 954, harmonic i)=6072641325707 :=
  append_harmonic 922 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 954 32=169337053438 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 346 986, harmonic i)=6241978379145 :=
  append_harmonic 954 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 986 32=161303213260 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 346 1018, harmonic i)=6403281592405 :=
  append_harmonic 986 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 1018 32=153586820405 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 346 1050, harmonic i)=6556868412810 :=
  append_harmonic 1018 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 1050 32=146188462107 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 346 1082, harmonic i)=6703056874917 :=
  append_harmonic 1050 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 1082 32=139039118333 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 346 1114, harmonic i)=6842095993250 :=
  append_harmonic 1082 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 1114 32=132111505713 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 346 1146, harmonic i)=6974207498963 :=
  append_harmonic 1114 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1146 32=125374480052 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 346 1178, harmonic i)=7099581979015 :=
  append_harmonic 1146 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1178 32=118777588710 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 346 1210, harmonic i)=7218359567725 :=
  append_harmonic 1178 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1210 32=113390004939 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 346 1242, harmonic i)=7331749572664 :=
  append_harmonic 1210 32 harmonicPrefix26 (by decide) part27

private theorem part28 : harmonicGroup 1242 32=110581783133 := by decide +kernel

private theorem harmonicPrefix28 : (∑ i∈Ico 346 1274, harmonic i)=7442331355797 :=
  append_harmonic 1242 32 harmonicPrefix27 (by decide) part28

private theorem part29 : harmonicGroup 1274 32=105309247004 := by decide +kernel

private theorem harmonicPrefix29 : (∑ i∈Ico 346 1306, harmonic i)=7547640602801 :=
  append_harmonic 1274 32 harmonicPrefix28 (by decide) part29

private theorem part30 : harmonicGroup 1306 32=97290236900 := by decide +kernel

private theorem harmonicPrefix30 : (∑ i∈Ico 346 1338, harmonic i)=7644930839701 :=
  append_harmonic 1306 32 harmonicPrefix29 (by decide) part30

private theorem part31 : harmonicGroup 1338 32=89310938463 := by decide +kernel

private theorem harmonicPrefix31 : (∑ i∈Ico 346 1370, harmonic i)=7734241778164 :=
  append_harmonic 1338 32 harmonicPrefix30 (by decide) part31

private theorem part32 : harmonicGroup 1370 32=81402442138 := by decide +kernel

private theorem harmonicPrefix32 : (∑ i∈Ico 346 1402, harmonic i)=7815644220302 :=
  append_harmonic 1370 32 harmonicPrefix31 (by decide) part32

private theorem part33 : harmonicGroup 1402 32=74840698416 := by decide +kernel

private theorem harmonicPrefix33 : (∑ i∈Ico 346 1434, harmonic i)=7890484918718 :=
  append_harmonic 1402 32 harmonicPrefix32 (by decide) part33

private theorem part34 : harmonicGroup 1434 32=72985166260 := by decide +kernel

private theorem harmonicPrefix34 : (∑ i∈Ico 346 1466, harmonic i)=7963470084978 :=
  append_harmonic 1434 32 harmonicPrefix33 (by decide) part34

private theorem part35 : harmonicGroup 1466 32=71665466906 := by decide +kernel

private theorem harmonicPrefix35 : (∑ i∈Ico 346 1498, harmonic i)=8035135551884 :=
  append_harmonic 1466 32 harmonicPrefix34 (by decide) part35

private theorem part36 : harmonicGroup 1498 32=70437902726 := by decide +kernel

private theorem harmonicPrefix36 : (∑ i∈Ico 346 1530, harmonic i)=8105573454610 :=
  append_harmonic 1498 32 harmonicPrefix35 (by decide) part36

private theorem part37 : harmonicGroup 1530 32=69346900248 := by decide +kernel

private theorem harmonicPrefix37 : (∑ i∈Ico 346 1562, harmonic i)=8174920354858 :=
  append_harmonic 1530 32 harmonicPrefix36 (by decide) part37

private theorem part38 : harmonicGroup 1562 32=68442318865 := by decide +kernel

private theorem harmonicPrefix38 : (∑ i∈Ico 346 1594, harmonic i)=8243362673723 :=
  append_harmonic 1562 32 harmonicPrefix37 (by decide) part38

private theorem part39 : harmonicGroup 1594 32=67728864168 := by decide +kernel

private theorem harmonicPrefix39 : (∑ i∈Ico 346 1626, harmonic i)=8311091537891 :=
  append_harmonic 1594 32 harmonicPrefix38 (by decide) part39

private theorem part40 : harmonicGroup 1626 32=67292651047 := by decide +kernel

private theorem harmonicPrefix40 : (∑ i∈Ico 346 1658, harmonic i)=8378384188938 :=
  append_harmonic 1626 32 harmonicPrefix39 (by decide) part40

private theorem part41 : harmonicGroup 1658 23=47840467083 := by decide +kernel

private theorem harmonicPrefix41 : (∑ i∈Ico 346 1681, harmonic i)=8426224656021 :=
  append_harmonic 1658 23 harmonicPrefix40 (by decide) part41

theorem harmonic_exact : (∑ i∈Ico 346 1681,harmonic i)=8426224656021 :=
  harmonicPrefix41

def spatialLimit (h : ℕ) : ℕ := if h<3439 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 3427≤ h) (last : h<3491) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 6806/scale:ℕ):ℤ) -
      ((8426224656021+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 1385 scale+117076464311 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H3427
