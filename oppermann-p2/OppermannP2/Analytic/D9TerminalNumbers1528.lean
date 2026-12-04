import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1528
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff612
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1528. -/

namespace OppermannP2.D9Terminal.H1528

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1528

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff612.output

private def lowerLane : ℕ := packedLowerTail% physical, 4150
private def topLane : ℕ := packedUpperTail% physical, 7067

def rough (h : ℕ) : ℕ := roughRead lowerLane 4150 h
def top (h : ℕ) : ℕ := topRead topLane 7067 h 2998 729

theorem rough_checked {h : ℕ} (last : h<1536) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1536) :
    (∑ i∈Ico 729 750,markedBitWords (expandQuarter physical) (offset h) 612 2998 i) ≤ top h :=
  top_le (start:=7067) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal612Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint612
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-612 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal612Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 612=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint612

open Lean Elab Term in
elab "terminal612Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper612 : ℕ := terminal612Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 612 2998 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-153]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-153]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper612⟩ 612 2998 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper612 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper612⟩ 612 2998 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 153 start,harmonic i)=a) (room : 153≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 153 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 153 32=1309191473692 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 153 185, harmonic i)=1309191473692 :=
  (harmonicGroup_eq 153 32).trans part0

private theorem part1 : harmonicGroup 185 32=1042247239344 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 153 217, harmonic i)=2351438713036 :=
  append_harmonic 185 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 217 32=849495825476 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 153 249, harmonic i)=3200934538512 :=
  append_harmonic 217 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 249 32=708005063327 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 153 281, harmonic i)=3908939601839 :=
  append_harmonic 249 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 281 32=602487652336 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 153 313, harmonic i)=4511427254175 :=
  append_harmonic 281 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 313 32=523271414446 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 153 345, harmonic i)=5034698668621 :=
  append_harmonic 313 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 345 32=466090297029 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 153 377, harmonic i)=5500788965650 :=
  append_harmonic 345 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 377 32=426935126671 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 153 409, harmonic i)=5927724092321 :=
  append_harmonic 377 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 409 32=391823011043 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 153 441, harmonic i)=6319547103364 :=
  append_harmonic 409 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 441 32=351250215196 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 153 473, harmonic i)=6670797318560 :=
  append_harmonic 441 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 473 32=313599982368 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 153 505, harmonic i)=6984397300928 :=
  append_harmonic 473 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 505 32=278628233387 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 153 537, harmonic i)=7263025534315 :=
  append_harmonic 505 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 537 32=252377698748 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 153 569, harmonic i)=7515403233063 :=
  append_harmonic 537 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 569 32=220269188949 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 153 601, harmonic i)=7735672422012 :=
  append_harmonic 569 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 601 32=180064867213 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 153 633, harmonic i)=7915737289225 :=
  append_harmonic 601 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 633 32=162237323968 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 153 665, harmonic i)=8077974613193 :=
  append_harmonic 633 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 665 32=154432361710 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 153 697, harmonic i)=8232406974903 :=
  append_harmonic 665 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 697 32=142367531350 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 153 729, harmonic i)=8374774506253 :=
  append_harmonic 697 32 harmonicPrefix16 (by decide) part17

theorem harmonic_exact : (∑ i∈Ico 153 729,harmonic i)=8374774506253 :=
  harmonicPrefix17

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1528)) 76582289613+576

theorem positive_height {h : ℕ} (first : 1528≤ h) (last : h<1536) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2998/scale:ℕ):ℤ) -
      ((8374774506253+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 612 scale+150186423119 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1528
