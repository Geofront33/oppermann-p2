import OppermannP2.HalfTerminalFiveStageCap

/-! The archived stage choices for all 442 five-column rows stay within stage 2428. -/

namespace OppermannP2.HalfTerminalFive.WitnessMap

set_option Elab.async false
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

abbrev total : ℕ := 11604544
abbrev horizon : ℕ := 2428

def tape : ℕ :=
  fiveStages% "data/handoff-2026-12-03/five/candidate-packed-witnesses.bin", 0, 11604544

private theorem checked : StageCap.check total horizon tape=true := by decide +kernel

def wordCount (i : ℕ) : ℕ :=
  if i<146 then 23920+16*i else 26244+4*(i-146)

private abbrev secondStart : ℕ := 23920*146+8*146*145

def offset (i : ℕ) : ℕ :=
  if i<146 then 23920*i+8*i*(i-1)
  else
    let j := i-146
    secondStart+26244*j+2*j*(j-1)

theorem offset_add_lt_total {i k : ℕ} (row : i<442) (inRow : k<wordCount i) :
    offset i+k<total := by
  by_cases early : i<146
  · have top : i≤145 := by omega
    have prev : i-1≤144 := by omega
    have start : offset i≤23920*145+8*145*144 := by
      simp only [offset,ite_eq_left early]
      exact add_le_add (Nat.mul_le_mul_left _ top)
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ top) prev)
    have count : wordCount i≤23920+16*145 := by
      simp only [wordCount,ite_eq_left early]
      exact add_le_add le_rfl (Nat.mul_le_mul_left _ top)
    exact ((Nat.add_lt_add_left inRow _).trans_le (Nat.add_le_add start count)).trans (by decide)
  · let j := i-146
    have top : j≤295 := by dsimp [j]; omega
    have prev : j-1≤294 := by omega
    have start : offset i≤secondStart+26244*295+2*295*294 := by
      simp only [offset,ite_eq_right early]
      exact add_le_add (add_le_add le_rfl (Nat.mul_le_mul_left _ top))
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ top) prev)
    have count : wordCount i≤26244+4*295 := by
      simp only [wordCount,ite_eq_right early]
      exact add_le_add le_rfl (Nat.mul_le_mul_left _ top)
    exact (Nat.add_lt_add_left inRow _).trans_le
      ((Nat.add_le_add start count).trans (by decide))

/-- Extract one row as a 16-bit stage table. Its checked digit bounds can be reused
when another row module supplies the same sliced numeral. -/
def slice (i : ℕ) : ℕ := (tape >>> (16*offset i)) % 2^(16*wordCount i)

theorem digit_slice {i k : ℕ} (inRow : k<wordCount i) :
    StageCap.digit (slice i) k=StageCap.digit tape (offset i+k) := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases part : b<16
  · have valid : 16*k+b<16*wordCount i := by omega
    simp only [StageCap.digit,slice,Nat.testBit_mod_two_pow,part,valid,
      Nat.testBit_shiftRight,Nat.mul_add,Nat.add_assoc]
    rfl
  · simp only [StageCap.digit,Nat.testBit_mod_two_pow,part]
    rfl

theorem selected_stage_bound {i k : ℕ} (row : i<442) (inRow : k<wordCount i) :
    StageCap.digit (slice i) k≤horizon := by
  rw [digit_slice inRow]
  exact StageCap.digit_le_of_check (by decide) checked (offset_add_lt_total row inRow)

theorem horizon_reached : StageCap.digit (slice 441) (7921-1664)=horizon := by decide +kernel

theorem seam_stage_bound {k : ℕ} (inRow : k<wordCount 37) :
    StageCap.digit (slice 37) k≤2246 :=
  StageCap.digit_le_of_check (cap:=2246) (by decide) (by decide +kernel) inRow

#print axioms selected_stage_bound
#print axioms horizon_reached
#print axioms seam_stage_bound

end OppermannP2.HalfTerminalFive.WitnessMap
