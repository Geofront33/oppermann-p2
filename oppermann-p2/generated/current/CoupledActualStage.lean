import CoupledDenseReadback
import OppermannP2.HalfTerminalSharedHardReplay

namespace OppermannP2.CoupledLattice.Packed

open LegendreP2 FiniteSieve SimdWords
open LegendreP2.FiniteSieve.Packed (Pair)
open HalfTerminalQuadratic Shared HardColumns
open HalfTerminalFive.RefinedImplicit (layoutGroup layout_group_score)
open CoupledSingleton Route

def hardWords (pair : Pair) : Words := ⟨pair.a, pair.b⟩

private theorem hard_table (pair : Pair) : denseTable (hardWords pair) = table pair := rfl

private theorem carry_read {tel nextTel increase hard : ℕ} {oldCap cap : ℤ}
    (gap : (increase:ℤ)=cap-oldCap)
    (accepted : capStep (terminalHigh+1) (Simd.Cache.make (terminalHigh+1)) tel increase hard = some nextTel) :
    ∀ s, (digit nextTel s:ℤ) = (digit tel s:ℤ)+(cap-oldCap)*(digit hard s:ℤ) := by
  intro s
  have proof := capStep_get (i:=s) accepted
  have cast : (digit nextTel s:ℤ) = (digit tel s:ℤ)+(digit hard s:ℤ)*(increase:ℤ) := by exact_mod_cast proof
  rw [cast, ←gap, mul_comm (increase:ℤ)]

theorem actual_stage_refines {stage tel nextTel increase : ℕ} {ordinary nextOrdinary : Pair}
    {mark after : Words} {control : StepInput}
    (hardChecked : HardColumns.update (128+stage) ordinary = some nextOrdinary)
    (gap : (increase:ℤ) = Route.cap (stage+1)-Route.cap stage)
    (carryChecked : capStep (terminalHigh+1) (Simd.Cache.make (terminalHigh+1)) tel increase ordinary.a = some nextTel)
    (coefficients : ∀ i < latticeLength,
      ValidCoefficients control i center (Route.cap stage) (Route.cap (stage+1)) (layoutGroup (128+stage)))
    (markedChecked : Packed.step latticeLength (Simd.Cache.make latticeLength)
      (actualInput (layoutGroup (128+stage)) tel nextTel (hardWords ordinary) (hardWords nextOrdinary) control)
      mark = some after) :
    Refines (Route.step stage (frameOf (hardWords ordinary) mark tel))
      (frameOf (hardWords nextOrdinary) after nextTel) := by
  have score : 0<(layoutGroup (128+stage)).score := by
    rw [layout_group_score]
    exact (by decide : 0<HalfTerminalFive.Layout.level 0).trans_le
      (HalfTerminalFive.Layout.level_mono (Nat.zero_le _))
  change Refines ((frameOf (hardWords ordinary) mark tel).advance round32 Grid.Q center
    (Route.cap stage) (Route.cap (stage+1)) (layoutGroup (128+stage)))
    (frameOf (hardWords nextOrdinary) after nextTel)
  refine dense_step_refines score coefficients ?_ (carry_read gap carryChecked) markedChecked
  intro s live
  obtain ⟨up, neg⟩ := HardColumns.update_at hardChecked live
  rw [hard_table, hard_table]
  exact ⟨up.symm, neg.symm⟩

#print axioms actual_stage_refines

end OppermannP2.CoupledLattice.Packed
