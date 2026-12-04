import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput3128
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff1264
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 3128. -/

namespace OppermannP2.D9Terminal.H3128

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput3128

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff1264.output

private def lowerLane : ℕ := packedLowerTail% physical, 852
private def topLane : ℕ := packedUpperTail% physical, 6977

def rough (h : ℕ) : ℕ := roughRead lowerLane 852 h
def top (h : ℕ) : ℕ := topRead topLane 6977 h 6208 1531

theorem rough_checked {h : ℕ} (last : h<3185) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<3185) :
    (∑ i∈Ico 1531 1552,markedBitWords (expandQuarter physical) (offset h) 1264 6208 i) ≤ top h :=
  top_le (start:=6977) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal1264Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint1264
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-1264 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal1264Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 1264=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint1264

open Lean Elab Term in
elab "terminal1264Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper1264 : ℕ := terminal1264Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 1264 6208 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-316]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-316]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper1264⟩ 1264 6208 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper1264 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper1264⟩ 1264 6208 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 316 start,harmonic i)=a) (room : 316≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 316 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 316 32=673513921242 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 316 348, harmonic i)=673513921242 :=
  (harmonicGroup_eq 316 32).trans part0

private theorem part1 : harmonicGroup 348 32=598854376511 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 316 380, harmonic i)=1272368297753 :=
  append_harmonic 348 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 380 32=536325442464 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 316 412, harmonic i)=1808693740217 :=
  append_harmonic 380 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 412 32=483187936198 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 316 444, harmonic i)=2291881676415 :=
  append_harmonic 412 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 444 32=437493603237 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 316 476, harmonic i)=2729375279652 :=
  append_harmonic 444 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 476 32=397800475897 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 316 508, harmonic i)=3127175755549 :=
  append_harmonic 476 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 508 32=363687402850 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 316 540, harmonic i)=3490863158399 :=
  append_harmonic 508 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 540 32=334384252786 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 316 572, harmonic i)=3825247411185 :=
  append_harmonic 540 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 572 32=308759629442 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 316 604, harmonic i)=4134007040627 :=
  append_harmonic 572 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 604 32=286343483604 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 316 636, harmonic i)=4420350524231 :=
  append_harmonic 604 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 636 32=266793158462 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 316 668, harmonic i)=4687143682693 :=
  append_harmonic 636 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 668 32=249843039576 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 316 700, harmonic i)=4936986722269 :=
  append_harmonic 668 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 700 32=235323564446 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 316 732, harmonic i)=5172310286715 :=
  append_harmonic 700 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 732 32=223127692136 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 316 764, harmonic i)=5395437978851 :=
  append_harmonic 732 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 764 32=213234066427 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 316 796, harmonic i)=5608672045278 :=
  append_harmonic 764 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 796 32=204896905153 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 316 828, harmonic i)=5813568950431 :=
  append_harmonic 796 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 828 32=197259933168 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 316 860, harmonic i)=6010828883599 :=
  append_harmonic 828 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 860 32=188728921494 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 316 892, harmonic i)=6199557805093 :=
  append_harmonic 860 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 892 32=178926284654 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 316 924, harmonic i)=6378484089747 :=
  append_harmonic 892 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 924 32=169592984228 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 316 956, harmonic i)=6548077073975 :=
  append_harmonic 924 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 956 32=160670040838 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 316 988, harmonic i)=6708747114813 :=
  append_harmonic 956 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 988 32=152077379045 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 316 1020, harmonic i)=6860824493858 :=
  append_harmonic 988 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 1020 32=143779403497 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 316 1052, harmonic i)=7004603897355 :=
  append_harmonic 1020 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 1052 32=135698454008 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 316 1084, harmonic i)=7140302351363 :=
  append_harmonic 1052 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 1084 32=127894805080 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 316 1116, harmonic i)=7268197156443 :=
  append_harmonic 1084 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1116 32=122985644275 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 316 1148, harmonic i)=7391182800718 :=
  append_harmonic 1116 32 harmonicPrefix24 (by decide) part25

private theorem part26 : harmonicGroup 1148 32=118792026982 := by decide +kernel

private theorem harmonicPrefix26 : (∑ i∈Ico 316 1180, harmonic i)=7509974827700 :=
  append_harmonic 1148 32 harmonicPrefix25 (by decide) part26

private theorem part27 : harmonicGroup 1180 32=109774105036 := by decide +kernel

private theorem harmonicPrefix27 : (∑ i∈Ico 316 1212, harmonic i)=7619748932736 :=
  append_harmonic 1180 32 harmonicPrefix26 (by decide) part27

private theorem part28 : harmonicGroup 1212 32=100195859024 := by decide +kernel

private theorem harmonicPrefix28 : (∑ i∈Ico 316 1244, harmonic i)=7719944791760 :=
  append_harmonic 1212 32 harmonicPrefix27 (by decide) part28

private theorem part29 : harmonicGroup 1244 32=90702757293 := by decide +kernel

private theorem harmonicPrefix29 : (∑ i∈Ico 316 1276, harmonic i)=7810647549053 :=
  append_harmonic 1244 32 harmonicPrefix28 (by decide) part29

private theorem part30 : harmonicGroup 1276 32=82554329788 := by decide +kernel

private theorem harmonicPrefix30 : (∑ i∈Ico 316 1308, harmonic i)=7893201878841 :=
  append_harmonic 1276 32 harmonicPrefix29 (by decide) part30

private theorem part31 : harmonicGroup 1308 32=80148127761 := by decide +kernel

private theorem harmonicPrefix31 : (∑ i∈Ico 316 1340, harmonic i)=7973350006602 :=
  append_harmonic 1308 32 harmonicPrefix30 (by decide) part31

private theorem part32 : harmonicGroup 1340 32=78556985611 := by decide +kernel

private theorem harmonicPrefix32 : (∑ i∈Ico 316 1372, harmonic i)=8051906992213 :=
  append_harmonic 1340 32 harmonicPrefix31 (by decide) part32

private theorem part33 : harmonicGroup 1372 32=77147970588 := by decide +kernel

private theorem harmonicPrefix33 : (∑ i∈Ico 316 1404, harmonic i)=8129054962801 :=
  append_harmonic 1372 32 harmonicPrefix32 (by decide) part33

private theorem part34 : harmonicGroup 1404 32=75869155907 := by decide +kernel

private theorem harmonicPrefix34 : (∑ i∈Ico 316 1436, harmonic i)=8204924118708 :=
  append_harmonic 1404 32 harmonicPrefix33 (by decide) part34

private theorem part35 : harmonicGroup 1436 32=74888475372 := by decide +kernel

private theorem harmonicPrefix35 : (∑ i∈Ico 316 1468, harmonic i)=8279812594080 :=
  append_harmonic 1436 32 harmonicPrefix34 (by decide) part35

private theorem part36 : harmonicGroup 1468 32=74151753573 := by decide +kernel

private theorem harmonicPrefix36 : (∑ i∈Ico 316 1500, harmonic i)=8353964347653 :=
  append_harmonic 1468 32 harmonicPrefix35 (by decide) part36

private theorem part37 : harmonicGroup 1500 31=70753186426 := by decide +kernel

private theorem harmonicPrefix37 : (∑ i∈Ico 316 1531, harmonic i)=8424717534079 :=
  append_harmonic 1500 31 harmonicPrefix36 (by decide) part37

theorem harmonic_exact : (∑ i∈Ico 316 1531,harmonic i)=8424717534079 :=
  harmonicPrefix37

def spatialLimit (h : ℕ) : ℕ := if h<3140 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 3128≤ h) (last : h<3185) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 6208/scale:ℕ):ℤ) -
      ((8424717534079+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 1264 scale+123907055970 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H3128
