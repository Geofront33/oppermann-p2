import OppermannP2.Analytic.AdaptiveD9CompactD3.Shared2000.Readout
import OppermannP2.Analytic.AdaptiveD9CompactD3.Shared1999.Readout
import OppermannP2.Analytic.AdaptiveD9BandGrossGrowth

/-! Two rough-mass slopes from the shared physical tables. The parity
index is relative to height 1995. -/

namespace OppermannP2.AdaptiveD9CompactBand1995Through2000

open HalfTable (scale)
open HalfTable.Packed (read)
open HalfTable.Packed.AdaptiveD9CompactD3
open AdaptiveD9BandPhysical (gross_cleared_of_steps rough_lower_of_steps)

set_option Elab.async false
set_option maxHeartbeats 0

def grossPhaseSteps (phase : Fin 2) : ℕ := 2-phase.val

noncomputable def panelRough (phase : Fin 2) (j : ℕ) : ℕ :=
  if phase.val=0 then scale-read Shared1999.Through252.row1 false (2-j)
  else scale-read Shared2000.Through252.row1 false (2-j)

def panelGrowth (phase : Fin 2) : ℕ :=
  if phase.val=0 then 110150243 else 110895426

theorem initial_rough (phase : Fin 2) :
    panelRough phase 0 = if phase.val=0 then 8788140153550 else 8788196157700 := by
  fin_cases phase <;> decide +kernel

private theorem checked_rough_steps : ∀ (phase : Fin 2) (j : Fin (grossPhaseSteps phase)),
    panelRough phase j.val+panelGrowth phase ≤ panelRough phase (j.val+1) := by
  intro phase
  fin_cases phase <;> decide +kernel

theorem rough_grows (phase : Fin 2) {j : ℕ} (room : j ≤ grossPhaseSteps phase) :
    panelRough phase 0+j*panelGrowth phase ≤ panelRough phase j :=
  rough_lower_of_steps (panelRough phase) (fun q inside => checked_rough_steps phase ⟨q,inside⟩) j room

theorem panel_rough_eq (phase : Fin 2) {j : ℕ} (room : j ≤ grossPhaseSteps phase) :
    let a := 1995+phase.val+2*j
    panelRough phase j=scale-
      if a%2=0 then Shared2000.Through252.tables 194 false (Shared2000.Readout.shift a)
      else Shared1999.Through252.tables 194 false (Shared1999.Readout.shift a) := by
  dsimp only
  unfold grossPhaseSteps at room
  have phaseFit := phase.isLt
  by_cases odd : phase.val=0
  · have mod_odd : (1995+phase.val+2*j)%2≠0 := by omega
    rw [panelRough,ite_eq_left odd,ite_eq_right mod_odd]
    have shift : (Shared1999.Readout.shift (1995+phase.val+2*j)+3)/4=2-j := by
      unfold Shared1999.Readout.shift AnchoredSeed.offset
      omega
    change scale-read Shared1999.Through252.row1 false (2-j) =
      scale-read Shared1999.Through252.row1 false ((Shared1999.Readout.shift (1995+phase.val+2*j)+3)/4)
    rw [shift]
  · have mod_even : (1995+phase.val+2*j)%2=0 := by omega
    rw [panelRough,ite_eq_right odd,ite_eq_left mod_even]
    have shift : (Shared2000.Readout.shift (1995+phase.val+2*j)+3)/4=2-j := by
      unfold Shared2000.Readout.shift AnchoredSeed.offset
      omega
    change scale-read Shared2000.Through252.row1 false (2-j) =
      scale-read Shared2000.Through252.row1 false ((Shared2000.Readout.shift (1995+phase.val+2*j)+3)/4)
    rw [shift]

theorem gross_from_panel_growth (phase : Fin 2) {j : ℕ} (room : j ≤ grossPhaseSteps phase) :
    let Y := 977+j
    let J := 1996+phase.val+2*j
    ((panelRough phase 0+j*panelGrowth phase:ℕ):ℝ)*(3*Y-J:ℕ)-2*Y ≤
      (Y:ℝ)*(panelRough phase j*FineD9.initialWord J Y/scale:ℕ) := by
  have cap : panelRough phase j ≤ scale := by unfold panelRough; split <;> exact Nat.sub_le ..
  exact gross_cleared_of_steps (panelRough phase)
    (fun q inside => checked_rough_steps phase ⟨q,inside⟩) room cap (by omega)

#print axioms initial_rough
#print axioms rough_grows
#print axioms panel_rough_eq
#print axioms gross_from_panel_growth

end OppermannP2.AdaptiveD9CompactBand1995Through2000
