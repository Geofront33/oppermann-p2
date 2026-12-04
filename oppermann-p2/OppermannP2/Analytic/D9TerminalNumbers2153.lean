import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput2153
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff870
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 2153. -/

namespace OppermannP2.D9Terminal.H2153

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput2153

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff870.output

private def lowerLane : ℕ := packedLowerTail% physical, 2854
private def topLane : ℕ := packedUpperTail% physical, 7031

def rough (h : ℕ) : ℕ := roughRead lowerLane 2854 h
def top (h : ℕ) : ℕ := topRead topLane 7031 h 4258 1044

theorem rough_checked {h : ℕ} (last : h<2184) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<2184) :
    (∑ i∈Ico 1044 1065,markedBitWords (expandQuarter physical) (offset h) 870 4258 i) ≤ top h :=
  top_le (start:=7031) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal870Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint870
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-870 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal870Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 870=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint870

open Lean Elab Term in
elab "terminal870Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper870 : ℕ := terminal870Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 870 4258 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-217]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-217]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper870⟩ 870 4258 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper870 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper870⟩ 870 4258 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 217 start,harmonic i)=a) (room : 217≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 217 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 217 32=939260419466 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 217 249, harmonic i)=939260419466 :=
  (harmonicGroup_eq 217 32).trans part0

private theorem part1 : harmonicGroup 249 32=809136716071 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 217 281, harmonic i)=1748397135537 :=
  append_harmonic 249 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 281 32=694514110345 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 217 313, harmonic i)=2442911245882 :=
  append_harmonic 281 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 313 32=602336346408 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 217 345, harmonic i)=3045247592290 :=
  append_harmonic 313 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 345 32=528185326759 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 217 377, harmonic i)=3573432919049 :=
  append_harmonic 345 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 377 32=468456532759 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 217 409, harmonic i)=4041889451808 :=
  append_harmonic 377 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 409 32=419432317296 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 217 441, harmonic i)=4461321769104 :=
  append_harmonic 409 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 441 32=379373002330 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 217 473, harmonic i)=4840694771434 :=
  append_harmonic 441 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 473 32=347185708735 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 217 505, harmonic i)=5187880480169 :=
  append_harmonic 473 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 505 32=322405611469 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 217 537, harmonic i)=5510286091638 :=
  append_harmonic 505 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 537 32=303581176911 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 217 569, harmonic i)=5813867268549 :=
  append_harmonic 537 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 569 32=287001100758 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 217 601, harmonic i)=6100868369307 :=
  append_harmonic 569 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 601 32=267124551234 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 217 633, harmonic i)=6367992920541 :=
  append_harmonic 601 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 633 32=247103721496 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 217 665, harmonic i)=6615096642037 :=
  append_harmonic 633 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 665 32=228293318122 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 217 697, harmonic i)=6843389960159 :=
  append_harmonic 665 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 697 32=210442086072 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 217 729, harmonic i)=7053832046231 :=
  append_harmonic 697 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 729 32=193310114547 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 217 761, harmonic i)=7247142160778 :=
  append_harmonic 729 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 761 32=181233481739 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 217 793, harmonic i)=7428375642517 :=
  append_harmonic 761 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 793 32=168956185207 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 217 825, harmonic i)=7597331827724 :=
  append_harmonic 793 32 harmonicPrefix17 (by decide) part18

private theorem part19 : harmonicGroup 825 32=148461652410 := by decide +kernel

private theorem harmonicPrefix19 : (∑ i∈Ico 217 857, harmonic i)=7745793480134 :=
  append_harmonic 825 32 harmonicPrefix18 (by decide) part19

private theorem part20 : harmonicGroup 857 32=128200935512 := by decide +kernel

private theorem harmonicPrefix20 : (∑ i∈Ico 217 889, harmonic i)=7873994415646 :=
  append_harmonic 857 32 harmonicPrefix19 (by decide) part20

private theorem part21 : harmonicGroup 889 32=118604832623 := by decide +kernel

private theorem harmonicPrefix21 : (∑ i∈Ico 217 921, harmonic i)=7992599248269 :=
  append_harmonic 889 32 harmonicPrefix20 (by decide) part21

private theorem part22 : harmonicGroup 921 32=115274699513 := by decide +kernel

private theorem harmonicPrefix22 : (∑ i∈Ico 217 953, harmonic i)=8107873947782 :=
  append_harmonic 921 32 harmonicPrefix21 (by decide) part22

private theorem part23 : harmonicGroup 953 32=112403010034 := by decide +kernel

private theorem harmonicPrefix23 : (∑ i∈Ico 217 985, harmonic i)=8220276957816 :=
  append_harmonic 953 32 harmonicPrefix22 (by decide) part23

private theorem part24 : harmonicGroup 985 32=109923100349 := by decide +kernel

private theorem harmonicPrefix24 : (∑ i∈Ico 217 1017, harmonic i)=8330200058165 :=
  append_harmonic 985 32 harmonicPrefix23 (by decide) part24

private theorem part25 : harmonicGroup 1017 27=90196741733 := by decide +kernel

private theorem harmonicPrefix25 : (∑ i∈Ico 217 1044, harmonic i)=8420396799898 :=
  append_harmonic 1017 27 harmonicPrefix24 (by decide) part25

theorem harmonic_exact : (∑ i∈Ico 217 1044,harmonic i)=8420396799898 :=
  harmonicPrefix25

def spatialLimit (h : ℕ) : ℕ := if h<2165 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 2153≤ h) (last : h<2184) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 4258/scale:ℕ):ℤ) -
      ((8420396799898+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 870 scale+129205233336 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H2153
