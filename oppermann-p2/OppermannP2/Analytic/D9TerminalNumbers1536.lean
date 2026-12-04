import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import TerminalSpatialReplay.D9TerminalSpatialInput1536
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff621
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1536. -/

namespace OppermannP2.D9Terminal.H1536

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from TerminalSpatialReplay.D9TerminalSpatialInput1536

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff621.output

private def lowerLane : ℕ := packedLowerTail% physical, 4122
private def topLane : ℕ := packedUpperTail% physical, 7079

def rough (h : ℕ) : ℕ := roughRead lowerLane 4122 h
def top (h : ℕ) : ℕ := topRead topLane 7079 h 3040 739

theorem rough_checked {h : ℕ} (last : h<1550) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1550) :
    (∑ i∈Ico 739 760,markedBitWords (expandQuarter physical) (offset h) 621 3040 i) ≤ top h :=
  top_le (start:=7079) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal621Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint621
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-621 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal621Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 621=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint621

open Lean Elab Term in
elab "terminal621Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper621 : ℕ := terminal621Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 621 3040 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-155]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-155]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper621⟩ 621 3040 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper621 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper621⟩ 621 3040 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 155 start,harmonic i)=a) (room : 155≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 155 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 155 32=1284739675167 := by decide +kernel

private theorem harmonicPrefix0 : (∑ i∈Ico 155 187, harmonic i)=1284739675167 :=
  (harmonicGroup_eq 155 32).trans part0

private theorem part1 : harmonicGroup 187 32=1034927393671 := by decide +kernel

private theorem harmonicPrefix1 : (∑ i∈Ico 155 219, harmonic i)=2319667068838 :=
  append_harmonic 187 32 harmonicPrefix0 (by decide) part1

private theorem part2 : harmonicGroup 219 32=845777458676 := by decide +kernel

private theorem harmonicPrefix2 : (∑ i∈Ico 155 251, harmonic i)=3165444527514 :=
  append_harmonic 219 32 harmonicPrefix1 (by decide) part2

private theorem part3 : harmonicGroup 251 32=707044861025 := by decide +kernel

private theorem harmonicPrefix3 : (∑ i∈Ico 155 283, harmonic i)=3872489388539 :=
  append_harmonic 251 32 harmonicPrefix2 (by decide) part3

private theorem part4 : harmonicGroup 283 32=603717242137 := by decide +kernel

private theorem harmonicPrefix4 : (∑ i∈Ico 155 315, harmonic i)=4476206630676 :=
  append_harmonic 283 32 harmonicPrefix3 (by decide) part4

private theorem part5 : harmonicGroup 315 32=526357549651 := by decide +kernel

private theorem harmonicPrefix5 : (∑ i∈Ico 155 347, harmonic i)=5002564180327 :=
  append_harmonic 315 32 harmonicPrefix4 (by decide) part5

private theorem part6 : harmonicGroup 347 32=471008343550 := by decide +kernel

private theorem harmonicPrefix6 : (∑ i∈Ico 155 379, harmonic i)=5473572523877 :=
  append_harmonic 347 32 harmonicPrefix5 (by decide) part6

private theorem part7 : harmonicGroup 379 32=432853817998 := by decide +kernel

private theorem harmonicPrefix7 : (∑ i∈Ico 155 411, harmonic i)=5906426341875 :=
  append_harmonic 379 32 harmonicPrefix6 (by decide) part7

private theorem part8 : harmonicGroup 411 32=398061874861 := by decide +kernel

private theorem harmonicPrefix8 : (∑ i∈Ico 155 443, harmonic i)=6304488216736 :=
  append_harmonic 411 32 harmonicPrefix7 (by decide) part8

private theorem part9 : harmonicGroup 443 32=357876158594 := by decide +kernel

private theorem harmonicPrefix9 : (∑ i∈Ico 155 475, harmonic i)=6662364375330 :=
  append_harmonic 443 32 harmonicPrefix8 (by decide) part9

private theorem part10 : harmonicGroup 475 32=320775527169 := by decide +kernel

private theorem harmonicPrefix10 : (∑ i∈Ico 155 507, harmonic i)=6983139902499 :=
  append_harmonic 475 32 harmonicPrefix9 (by decide) part10

private theorem part11 : harmonicGroup 507 32=285991159183 := by decide +kernel

private theorem harmonicPrefix11 : (∑ i∈Ico 155 539, harmonic i)=7269131061682 :=
  append_harmonic 507 32 harmonicPrefix10 (by decide) part11

private theorem part12 : harmonicGroup 539 32=260276467044 := by decide +kernel

private theorem harmonicPrefix12 : (∑ i∈Ico 155 571, harmonic i)=7529407528726 :=
  append_harmonic 539 32 harmonicPrefix11 (by decide) part12

private theorem part13 : harmonicGroup 571 32=229122362516 := by decide +kernel

private theorem harmonicPrefix13 : (∑ i∈Ico 155 603, harmonic i)=7758529891242 :=
  append_harmonic 571 32 harmonicPrefix12 (by decide) part13

private theorem part14 : harmonicGroup 603 32=189214142085 := by decide +kernel

private theorem harmonicPrefix14 : (∑ i∈Ico 155 635, harmonic i)=7947744033327 :=
  append_harmonic 603 32 harmonicPrefix13 (by decide) part14

private theorem part15 : harmonicGroup 635 32=172257120350 := by decide +kernel

private theorem harmonicPrefix15 : (∑ i∈Ico 155 667, harmonic i)=8120001153677 :=
  append_harmonic 635 32 harmonicPrefix14 (by decide) part15

private theorem part16 : harmonicGroup 667 32=168858143938 := by decide +kernel

private theorem harmonicPrefix16 : (∑ i∈Ico 155 699, harmonic i)=8288859297615 :=
  append_harmonic 667 32 harmonicPrefix15 (by decide) part16

private theorem part17 : harmonicGroup 699 32=168246946602 := by decide +kernel

private theorem harmonicPrefix17 : (∑ i∈Ico 155 731, harmonic i)=8457106244217 :=
  append_harmonic 699 32 harmonicPrefix16 (by decide) part17

private theorem part18 : harmonicGroup 731 8=43611477604 := by decide +kernel

private theorem harmonicPrefix18 : (∑ i∈Ico 155 739, harmonic i)=8500717721821 :=
  append_harmonic 731 8 harmonicPrefix17 (by decide) part18

theorem harmonic_exact : (∑ i∈Ico 155 739,harmonic i)=8500717721821 :=
  harmonicPrefix18

def spatialLimit (h : ℕ) : ℕ := BrunBudget.productWord (heightWord (h-1536)) 86935520476+584

theorem positive_height {h : ℕ} (first : 1536≤ h) (last : h<1550) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 3040/scale:ℕ):ℤ) -
      ((8500717721821+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 621 scale+131010097000 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1536
