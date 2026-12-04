import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput3073
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff1241
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 3073. -/

namespace OppermannP2.D9Terminal.H3073

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput3073

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff1241.output

private def lowerLane : ℕ := packedLowerTail% physical, 966
private def topLane : ℕ := packedUpperTail% physical, 6983

def rough (h : ℕ) : ℕ := roughRead lowerLane 966 h
def top (h : ℕ) : ℕ := topRead topLane 6983 h 6098 1504

theorem rough_checked {h : ℕ} (last : h<3128) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<3128) :
    (∑ i∈Ico 1504 1525,markedBitWords (expandQuarter physical) (offset h) 1241 6098 i) ≤ top h :=
  top_le (start:=6983) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal1241Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint1241
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-1241 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal1241Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 1241=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint1241

open Lean Elab Term in
elab "terminal1241Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper1241 : ℕ := terminal1241Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 1241 6098 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-310]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-310]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper1241⟩ 1241 6098 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper1241 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper1241⟩ 1241 6098 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 310 start,harmonic i)=a) (room : 310≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 310 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 310 32=680278235844 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 310 342, harmonic i)=680278235844 :=
  (harmonicGroup_eq 310 32).trans part0

private theorem part1 : harmonicGroup 342 32=608664379066 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 310 374, harmonic i)=1288942614910 :=
  append_harmonic 342 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 374 32=544102269633 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 310 406, harmonic i)=1833044884543 :=
  append_harmonic 374 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 406 32=489373281246 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 310 438, harmonic i)=2322418165789 :=
  append_harmonic 406 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 438 32=442428963521 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 310 470, harmonic i)=2764847129310 :=
  append_harmonic 438 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 470 32=401726842880 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 310 502, harmonic i)=3166573972190 :=
  append_harmonic 470 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 502 32=366927810265 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 310 534, harmonic i)=3533501782455 :=
  append_harmonic 502 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 534 32=337018616468 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 310 566, harmonic i)=3870520398923 :=
  append_harmonic 534 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 566 32=310907891576 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 310 598, harmonic i)=4181428290499 :=
  append_harmonic 566 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 598 32=288143743513 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 310 630, harmonic i)=4469572034012 :=
  append_harmonic 598 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 630 32=268343526174 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 310 662, harmonic i)=4737915560186 :=
  append_harmonic 630 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 662 32=251242043435 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 310 694, harmonic i)=4989157603621 :=
  append_harmonic 662 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 694 32=236681415616 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 310 726, harmonic i)=5225839019237 :=
  append_harmonic 694 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 726 32=224584271546 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 310 758, harmonic i)=5450423290783 :=
  append_harmonic 726 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 758 32=214819796915 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 310 790, harmonic i)=5665243087698 :=
  append_harmonic 758 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 790 32=206434624292 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 310 822, harmonic i)=5871677711990 :=
  append_harmonic 790 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 822 32=198597435404 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 310 854, harmonic i)=6070275147394 :=
  append_harmonic 822 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 854 32=189032135715 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 310 886, harmonic i)=6259307283109 :=
  append_harmonic 854 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 886 32=179006864061 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 310 918, harmonic i)=6438314147170 :=
  append_harmonic 886 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 918 32=169496521589 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 310 950, harmonic i)=6607810668759 :=
  append_harmonic 918 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 950 32=160375728444 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 310 982, harmonic i)=6768186397203 :=
  append_harmonic 950 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 982 32=151589323709 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 310 1014, harmonic i)=6919775720912 :=
  append_harmonic 982 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 1014 32=143079365718 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 310 1046, harmonic i)=7062855086630 :=
  append_harmonic 1014 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 1046 32=134803903455 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 310 1078, harmonic i)=7197658990085 :=
  append_harmonic 1046 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 1078 32=127527194050 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 310 1110, harmonic i)=7325186184135 :=
  append_harmonic 1078 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1110 32=123756326579 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 310 1142, harmonic i)=7448942510714 :=
  append_harmonic 1110 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1142 32=116981406203 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 310 1174, harmonic i)=7565923916917 :=
  append_harmonic 1142 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1174 32=106993713509 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 310 1206, harmonic i)=7672917630426 :=
  append_harmonic 1174 32 harmonicPrefix26 (by decide) part27

private theorem part28 : harmonicGroup 1206 32=97119332892 := by decide +kernel

private theorem harmonicPrefix28 : (∑ i∈Ico 310 1238, harmonic i)=7770036963318 :=
  append_harmonic 1206 32 harmonicPrefix27 (by decide) part28

private theorem part29 : harmonicGroup 1238 32=87379933352 := by decide +kernel

private theorem harmonicPrefix29 : (∑ i∈Ico 310 1270, harmonic i)=7857416896670 :=
  append_harmonic 1238 32 harmonicPrefix28 (by decide) part29

private theorem part30 : harmonicGroup 1270 32=82351940070 := by decide +kernel

private theorem harmonicPrefix30 : (∑ i∈Ico 310 1302, harmonic i)=7939768836740 :=
  append_harmonic 1270 32 harmonicPrefix29 (by decide) part30

private theorem part31 : harmonicGroup 1302 32=80669064668 := by decide +kernel

private theorem harmonicPrefix31 : (∑ i∈Ico 310 1334, harmonic i)=8020437901408 :=
  append_harmonic 1302 32 harmonicPrefix30 (by decide) part31

private theorem part32 : harmonicGroup 1334 32=79124003459 := by decide +kernel

private theorem harmonicPrefix32 : (∑ i∈Ico 310 1366, harmonic i)=8099561904867 :=
  append_harmonic 1334 32 harmonicPrefix31 (by decide) part32

private theorem part33 : harmonicGroup 1366 32=77770393296 := by decide +kernel

private theorem harmonicPrefix33 : (∑ i∈Ico 310 1398, harmonic i)=8177332298163 :=
  append_harmonic 1366 32 harmonicPrefix32 (by decide) part33

private theorem part34 : harmonicGroup 1398 32=76566400592 := by decide +kernel

private theorem harmonicPrefix34 : (∑ i∈Ico 310 1430, harmonic i)=8253898698755 :=
  append_harmonic 1398 32 harmonicPrefix33 (by decide) part34

private theorem part35 : harmonicGroup 1430 32=75694529339 := by decide +kernel

private theorem harmonicPrefix35 : (∑ i∈Ico 310 1462, harmonic i)=8329593228094 :=
  append_harmonic 1430 32 harmonicPrefix34 (by decide) part35

private theorem part36 : harmonicGroup 1462 32=74860992417 := by decide +kernel

private theorem harmonicPrefix36 : (∑ i∈Ico 310 1494, harmonic i)=8404454220511 :=
  append_harmonic 1462 32 harmonicPrefix35 (by decide) part36

private theorem part37 : harmonicGroup 1494 10=22954175964 := by decide +kernel

private theorem harmonicPrefix37 : (∑ i∈Ico 310 1504, harmonic i)=8427408396475 :=
  append_harmonic 1494 10 harmonicPrefix36 (by decide) part37

theorem harmonic_exact : (∑ i∈Ico 310 1504,harmonic i)=8427408396475 :=
  harmonicPrefix37

def spatialLimit (h : ℕ) : ℕ := if h<3085 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 3073≤ h) (last : h<3128) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 6098/scale:ℕ):ℤ) -
      ((8427408396475+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 1241 scale+126327079166 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H3073
