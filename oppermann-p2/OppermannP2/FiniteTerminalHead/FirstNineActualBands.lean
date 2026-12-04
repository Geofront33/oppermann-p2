import OppermannP2.HalfTerminalQuadraticRebate800BandRead
import OppermannP2.HalfTerminalQuadraticRebate800OrdinaryStages3To8

namespace OppermannP2.HalfTerminalQuadratic.Rebate800RightEndpoints.FirstNineActualBands

open Rebate800Budget (rowLo rowHi trimAt)
open Rebate800Schedule (count level headSlot recordedStage State)
open Rebate800FeeData (fees)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

private def columns : List BandColumn := ordinaryHeadBands% 1600, 9

private theorem cover : checkBandSlice 25000 1600 columns = true := by decide +kernel

private def column (j : Fin 9) : BandColumn := columns[j.val]?.getD ⟨0,0⟩

private theorem column_lookup (j : Fin 9) : columns[j.val]? = some (column j) := by
  fin_cases j <;> rfl

noncomputable def stageWords (j : Fin 9) : TerminalWords :=
  match j.val with
  | 0 => Rebate800Initial.initial
  | 1 => Rebate800OrdinaryStage1.saved
  | 2 => Rebate800OrdinaryStage2.packed.read
  | 3 => Rebate800OrdinaryStage3.packed.read
  | 4 => Rebate800OrdinaryStage4.packed.read
  | 5 => Rebate800OrdinaryStage5.packed.read
  | 6 => Rebate800OrdinaryStage6.packed.read
  | 7 => Rebate800OrdinaryStage7.packed.read
  | 8 => Rebate800OrdinaryStage8.packed.read
  | _ => Rebate800Initial.initial

private theorem words_valid {n A lo hi : ℕ} (large : 2^60 ≤ n) (fits : lo ≤ 33536)
    (inside : InFiniteScore lo hi n) (scope : hi ≤ 31296) (side : A=n^2 ∨ A=n*(n+1))
    (j : Fin 9) : State n A lo j.val (stageWords j) := by
  fin_cases j
  · exact Rebate800Initial.stage0_sound large fits inside
  · exact Rebate800OrdinaryStage1.first_state large fits inside scope side
  · exact Rebate800OrdinaryStage2.state large fits inside scope side
  · exact Rebate800OrdinaryStage3.state large fits inside scope side
  · exact Rebate800OrdinaryStage4.state large fits inside scope side
  · exact Rebate800OrdinaryStage5.state large fits inside scope side
  · exact Rebate800OrdinaryStage6.state large fits inside scope side
  · exact Rebate800OrdinaryStage7.state large fits inside scope side
  · exact Rebate800OrdinaryStage8.state large fits inside scope side

private theorem points (j : Fin 9) : (column j).checkPoints (stageWords j) = true := by
  fin_cases j <;> decide +kernel

theorem read {n A : ℕ} {i : Fin 544}
    (large : 2^60 ≤ n) (fits : rowLo i ≤ 33536) (inside : InFiniteScore (rowLo i) (rowHi i) n)
    (scope : rowHi i ≤ 31296) (side : A=n^2 ∨ A=n*(n+1)) (j : Fin 9) :
    let score := 1600+j.val
    ∃ slot offset words, slot ≤ count ∧ level (recordedStage slot) ≤ score ∧ offset ≤ 512 ∧
      State n A (rowLo i) slot words ∧
      rawOffer words (feeAddress (rowLo i) score offset) (rowHi i-rowLo i+offset) ≤
        (trimAt i*(fees i score+25000):ℕ) := by
  have fixed : headSlot (1600+j.val) = j.val := by fin_cases j <;> rfl
  have physical := words_valid large fits inside scope side j
  have atScore := checked_band_column cover (column_lookup j)
  apply BandColumn.read (by omega : 1600+j.val<8193) atScore ?_ (points j)
  simpa only [fixed] using physical

theorem head_evidence (j : Fin 9) {k : ℕ} (low : 1600≤k) (high : k<8193) (used : headSlot k=j.val) :
    ∃ band : BandColumn, checkCoverAt 25000 k 0 band.bands = true ∧
      band.checkPoints (stageWords j) = true := by
  have isSmall := j.isLt
  have score : 1600+j.val=k := by
    unfold Rebate800Schedule.headSlot Rebate800Schedule.count at used
    split_ifs at used <;> omega
  refine ⟨column j,?_,points j⟩
  rw [←score]
  exact checked_band_column cover (column_lookup j)

#print axioms read

end OppermannP2.HalfTerminalQuadratic.Rebate800RightEndpoints.FirstNineActualBands
