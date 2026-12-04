import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput2093
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff846
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 2093. -/

namespace OppermannP2.D9Terminal.H2093

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput2093

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff846.output

private def lowerLane : ℕ := packedLowerTail% physical, 2976
private def topLane : ℕ := packedUpperTail% physical, 7033

def rough (h : ℕ) : ℕ := roughRead lowerLane 2976 h
def top (h : ℕ) : ℕ := topRead topLane 7033 h 4138 1014

theorem rough_checked {h : ℕ} (last : h<2123) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<2123) :
    (∑ i∈Ico 1014 1035,markedBitWords (expandQuarter physical) (offset h) 846 4138 i) ≤ top h :=
  top_le (start:=7033) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal846Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint846
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-846 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal846Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 846=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint846

open Lean Elab Term in
elab "terminal846Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper846 : ℕ := terminal846Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 846 4138 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-211]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-211]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper846⟩ 846 4138 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper846 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper846⟩ 846 4138 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 211 start,harmonic i)=a) (room : 211≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 211 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 211 32=963614246769 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 211 243, harmonic i)=963614246769 :=
  (harmonicGroup_eq 211 32).trans part0

private theorem part1 : harmonicGroup 243 32=826572082919 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 211 275, harmonic i)=1790186329688 :=
  append_harmonic 243 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 275 32=706818179072 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 211 307, harmonic i)=2497004508760 :=
  append_harmonic 275 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 307 32=611064819372 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 211 339, harmonic i)=3108069328132 :=
  append_harmonic 307 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 339 32=534684035217 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 211 371, harmonic i)=3642753363349 :=
  append_harmonic 339 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 371 32=473291888882 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 211 403, harmonic i)=4116045252231 :=
  append_harmonic 371 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 403 32=423203736611 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 211 435, harmonic i)=4539248988842 :=
  append_harmonic 403 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 435 32=382610977416 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 211 467, harmonic i)=4921859966258 :=
  append_harmonic 435 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 467 32=350462749268 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 211 499, harmonic i)=5272322715526 :=
  append_harmonic 467 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 499 32=326266362427 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 211 531, harmonic i)=5598589077953 :=
  append_harmonic 499 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 531 32=307326691917 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 211 563, harmonic i)=5905915769870 :=
  append_harmonic 531 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 563 32=289247310183 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 211 595, harmonic i)=6195163080053 :=
  append_harmonic 563 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 595 32=267478153075 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 211 627, harmonic i)=6462641233128 :=
  append_harmonic 595 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 627 32=246728104922 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 211 659, harmonic i)=6709369338050 :=
  append_harmonic 627 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 659 32=227287588647 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 211 691, harmonic i)=6936656926697 :=
  append_harmonic 659 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 691 32=208719320041 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 211 723, harmonic i)=7145376246738 :=
  append_harmonic 691 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 723 32=191908988069 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 211 755, harmonic i)=7337285234807 :=
  append_harmonic 723 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 755 32=181902211378 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 211 787, harmonic i)=7519187446185 :=
  append_harmonic 755 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 787 32=162569270106 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 211 819, harmonic i)=7681756716291 :=
  append_harmonic 787 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 819 32=140838876984 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 211 851, harmonic i)=7822595593275 :=
  append_harmonic 819 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 851 32=124278087000 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 211 883, harmonic i)=7946873680275 :=
  append_harmonic 851 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 883 32=120022133813 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 211 915, harmonic i)=8066895814088 :=
  append_harmonic 883 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 915 32=116734712706 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 211 947, harmonic i)=8183630526794 :=
  append_harmonic 915 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 947 32=114016589557 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 211 979, harmonic i)=8297647116351 :=
  append_harmonic 947 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 979 32=110889110480 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 211 1011, harmonic i)=8408536226831 :=
  append_harmonic 979 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1011 3=10134002159 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 211 1014, harmonic i)=8418670228990 :=
  append_harmonic 1011 3 harmonicPrefix24 (by decide) part25

theorem harmonic_exact : (∑ i∈Ico 211 1014,harmonic i)=8418670228990 :=
  harmonicPrefix25

def spatialLimit (h : ℕ) : ℕ := if h<2105 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 2093≤ h) (last : h<2123) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 4138/scale:ℕ):ℤ) -
      ((8418670228990+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 846 scale+128813334853 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H2093
