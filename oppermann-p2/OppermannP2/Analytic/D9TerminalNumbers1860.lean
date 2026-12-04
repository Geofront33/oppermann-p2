import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.Analytic.D9TerminalSpatialInput1860
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff751
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1860. -/

namespace OppermannP2.D9Terminal.H1860

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)
open private levelsData from OppermannP2.Analytic.D9TerminalSpatialInput1860

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff751.output

private def lowerLane : ℕ := packedLowerTail% physical, 3450
private def topLane : ℕ := packedUpperTail% physical, 7040

def rough (h : ℕ) : ℕ := roughRead lowerLane 3450 h
def top (h : ℕ) : ℕ := topRead topLane 7040 h 3672 897

theorem rough_checked {h : ℕ} (last : h<1883) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1883) :
    (∑ i∈Ico 897 918,markedBitWords (expandQuarter physical) (offset h) 751 3672 i) ≤ top h :=
  top_le (start:=7040) (by rfl) (by unfold offset; omega) (by decide)

open Lean Elab Term in
elab "terminal751Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.terminalCheckpoint751
  let some (_,_,rhs) := info.type.eq?
    | throwError "expected an exact score-751 checkpoint"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal751Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 751=some snapshot :=
  TailA8Repriced.NoFinitePsi.terminalCheckpoint751

open Lean Elab Term in
elab "terminal751Upper%" : term => do
  let decl ← getConstInfo ``snapshot
  let some word := LegendreP2.ProofNumeral.read? decl.value!.getAppArgs[1]!
    | throwError "expected the certified upper lane"
  return mkRawNatLit word

private def upper751 : ℕ := terminal751Upper%

noncomputable def harmonic (i : ℕ) : ℕ := harmonicAt snapshot 751 3672 (level i) i

private theorem levelData_fit : levelsData.toList.all (fun j => decide (j<levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i<levels := by
  unfold level
  cases h : levelsData[i-187]? with
  | none => simp [levels]
  | some j =>
    have hm : levelsData.toList[i-187]?=some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levelData_fit j (List.mem_of_getElem? hm))

private def harmonicGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map (fun i => harmonicAt ⟨0,upper751⟩ 751 3672 (level i) i)).sum

private theorem harmonicGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),harmonic i)=harmonicGroup start count := by
  have unpack : snapshot.side true=upper751 := rfl
  have read (i : ℕ) : harmonic i=harmonicAt ⟨0,upper751⟩ 751 3672 (level i) i := by
    unfold harmonic harmonicAt Words.cell
    rw [unpack]
    rfl
  simp only [read,harmonicGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_harmonic (start count : ℕ) {a b : ℕ}
    (preceding : (∑ i∈Ico 187 start,harmonic i)=a) (room : 187≤ start)
    (chunk : harmonicGroup start count=b) :
    (∑ i∈Ico 187 (start+count),harmonic i)=a+b := by
  rw [←sum_Ico_consecutive harmonic room (Nat.le_add_right _ _),preceding,harmonicGroup_eq,chunk]

private theorem part0 : harmonicGroup 187 32 =
    1066431180305 := by decide +kernel

private theorem prefix0 : type_of% ((harmonicGroup_eq 187 32).trans part0) :=
  (harmonicGroup_eq 187 32).trans part0

private theorem part1 : harmonicGroup 219 32 =
    905042853419 := by decide +kernel

private theorem prefix1 : type_of% (append_harmonic 219 32 prefix0 (by decide) part1) :=
  append_harmonic 219 32 prefix0 (by decide) part1

private theorem part2 : harmonicGroup 251 32 =
    761139851335 := by decide +kernel

private theorem prefix2 : type_of% (append_harmonic 251 32 prefix1 (by decide) part2) :=
  append_harmonic 251 32 prefix1 (by decide) part2

private theorem part3 : harmonicGroup 283 32 =
    649073739521 := by decide +kernel

private theorem prefix3 : type_of% (append_harmonic 283 32 prefix2 (by decide) part3) :=
  append_harmonic 283 32 prefix2 (by decide) part3

private theorem part4 : harmonicGroup 315 32 =
    562406701851 := by decide +kernel

private theorem prefix4 : type_of% (append_harmonic 315 32 prefix3 (by decide) part4) :=
  append_harmonic 315 32 prefix3 (by decide) part4

private theorem part5 : harmonicGroup 347 32 =
    493768912496 := by decide +kernel

private theorem prefix5 : type_of% (append_harmonic 347 32 prefix4 (by decide) part5) :=
  append_harmonic 347 32 prefix4 (by decide) part5

private theorem part6 : harmonicGroup 379 32 =
    439472871045 := by decide +kernel

private theorem prefix6 : type_of% (append_harmonic 379 32 prefix5 (by decide) part6) :=
  append_harmonic 379 32 prefix5 (by decide) part6

private theorem part7 : harmonicGroup 411 32 =
    397515654646 := by decide +kernel

private theorem prefix7 : type_of% (append_harmonic 411 32 prefix6 (by decide) part7) :=
  append_harmonic 411 32 prefix6 (by decide) part7

private theorem part8 : harmonicGroup 443 32 =
    366931843794 := by decide +kernel

private theorem prefix8 : type_of% (append_harmonic 443 32 prefix7 (by decide) part8) :=
  append_harmonic 443 32 prefix7 (by decide) part8

private theorem part9 : harmonicGroup 475 32 =
    343307128901 := by decide +kernel

private theorem prefix9 : type_of% (append_harmonic 475 32 prefix8 (by decide) part9) :=
  append_harmonic 475 32 prefix8 (by decide) part9

private theorem part10 : harmonicGroup 507 32 =
    318914736392 := by decide +kernel

private theorem prefix10 : type_of% (append_harmonic 507 32 prefix9 (by decide) part10) :=
  append_harmonic 507 32 prefix9 (by decide) part10

private theorem part11 : harmonicGroup 539 32 =
    291453262919 := by decide +kernel

private theorem prefix11 : type_of% (append_harmonic 539 32 prefix10 (by decide) part11) :=
  append_harmonic 539 32 prefix10 (by decide) part11

private theorem part12 : harmonicGroup 571 32 =
    266001472032 := by decide +kernel

private theorem prefix12 : type_of% (append_harmonic 571 32 prefix11 (by decide) part12) :=
  append_harmonic 571 32 prefix11 (by decide) part12

private theorem part13 : harmonicGroup 603 32 =
    241978639005 := by decide +kernel

private theorem prefix13 : type_of% (append_harmonic 603 32 prefix12 (by decide) part13) :=
  append_harmonic 603 32 prefix12 (by decide) part13

private theorem part14 : harmonicGroup 635 32 =
    219665858124 := by decide +kernel

private theorem prefix14 : type_of% (append_harmonic 635 32 prefix13 (by decide) part14) :=
  append_harmonic 635 32 prefix13 (by decide) part14

private theorem part15 : harmonicGroup 667 32 =
    205782200842 := by decide +kernel

private theorem prefix15 : type_of% (append_harmonic 667 32 prefix14 (by decide) part15) :=
  append_harmonic 667 32 prefix14 (by decide) part15

private theorem part16 : harmonicGroup 699 32 =
    181510053016 := by decide +kernel

private theorem prefix16 : type_of% (append_harmonic 699 32 prefix15 (by decide) part16) :=
  append_harmonic 699 32 prefix15 (by decide) part16

private theorem part17 : harmonicGroup 731 32 =
    154053033532 := by decide +kernel

private theorem prefix17 : type_of% (append_harmonic 731 32 prefix16 (by decide) part17) :=
  append_harmonic 731 32 prefix16 (by decide) part17

private theorem part18 : harmonicGroup 763 32 =
    138369703584 := by decide +kernel

private theorem prefix18 : type_of% (append_harmonic 763 32 prefix17 (by decide) part18) :=
  append_harmonic 763 32 prefix17 (by decide) part18

private theorem part19 : harmonicGroup 795 32 =
    133821348308 := by decide +kernel

private theorem prefix19 : type_of% (append_harmonic 795 32 prefix18 (by decide) part19) :=
  append_harmonic 795 32 prefix18 (by decide) part19

private theorem part20 : harmonicGroup 827 32 =
    129944730961 := by decide +kernel

private theorem prefix20 : type_of% (append_harmonic 827 32 prefix19 (by decide) part20) :=
  append_harmonic 827 32 prefix19 (by decide) part20

private theorem part21 : harmonicGroup 859 32 =
    126014366846 := by decide +kernel

private theorem prefix21 : type_of% (append_harmonic 859 32 prefix20 (by decide) part21) :=
  append_harmonic 859 32 prefix20 (by decide) part21

private theorem part22 : harmonicGroup 891 6 =
    22959456212 := by decide +kernel

private theorem prefix22 : type_of% (append_harmonic 891 6 prefix21 (by decide) part22) :=
  append_harmonic 891 6 prefix21 (by decide) part22

theorem harmonic_exact : (∑ i∈Ico 187 897,harmonic i)=8415559599086 := by
  exact prefix22

def spatialLimit (h : ℕ) : ℕ := if h<1872 then 57000000000 else 3000000000

theorem positive_height {h : ℕ} (first : 1860≤ h) (last : h<1883) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 3672/scale:ℕ):ℤ) -
      ((8415559599086+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 751 scale+130440308840 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1860
