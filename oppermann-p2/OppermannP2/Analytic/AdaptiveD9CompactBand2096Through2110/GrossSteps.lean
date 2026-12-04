import OppermannP2.Analytic.AdaptiveD9CompactD3.Shared2110.Readout
import OppermannP2.Analytic.AdaptiveD9CompactD3.Shared2109.Readout
import OppermannP2.Analytic.AdaptiveD9BandGrossGrowth

/-! Two rough-mass slopes from the shared physical tables. The parity
index is relative to height 2096. -/

namespace OppermannP2.AdaptiveD9CompactBand2096Through2110

open HalfTable (scale)
open HalfTable.Packed (read)
open HalfTable.Packed.AdaptiveD9CompactD3
open AdaptiveD9BandPhysical (gross_cleared_of_steps rough_lower_of_steps)

set_option Elab.async false
set_option maxHeartbeats 0

def grossPhaseSteps (_ : Fin 2) : ℕ := 6

noncomputable def panelRough (p : Fin 2) (j : ℕ) : ℕ :=
  if p.val=0 then scale-read Shared2110.Through252.row11 false (7-j)
  else scale-read Shared2109.Through252.row11 false (6-j)

def panelGrowth (p : Fin 2) : ℕ :=
  if p.val=0 then 102303479 else 101648026

theorem initial_rough (p : Fin 2) :
    panelRough p 0 = if p.val=0 then 8787917322953 else 8787972052889 := by
  fin_cases p <;> decide +kernel

private theorem checked_rough_steps : ∀ (p : Fin 2) (j : Fin (grossPhaseSteps p)),
    panelRough p j.val+panelGrowth p ≤ panelRough p (j.val+1) := by
  intro p
  fin_cases p <;> decide +kernel

theorem rough_grows (p : Fin 2) {j : ℕ} (room : j ≤ grossPhaseSteps p) :
    panelRough p 0+j*panelGrowth p ≤ panelRough p j :=
  rough_lower_of_steps (panelRough p) (fun q inside => checked_rough_steps p ⟨q,inside⟩) j room

set_option maxRecDepth 12000 in
theorem panel_rough_eq (p : Fin 2) {j : ℕ} (room : j ≤ grossPhaseSteps p) :
    let a := 2096+p.val+2*j
    panelRough p j=scale-
      if a%2=0 then Shared2110.Through252.tables 204 false (Shared2110.Readout.shift a)
      else Shared2109.Through252.tables 204 false (Shared2109.Readout.shift a) := by
  dsimp only
  unfold grossPhaseSteps at room
  have phaseFit := p.isLt
  by_cases even : p.val=0
  · have parity : (2096+p.val+2*j)%2=0 := by omega
    rw [panelRough,ite_eq_left even,ite_eq_left parity]
    have shift : (Shared2110.Readout.shift (2096+p.val+2*j)+3)/4=7-j := by
      unfold Shared2110.Readout.shift AnchoredSeed.offset
      omega
    change scale-read Shared2110.Through252.row11 false (7-j) =
      scale-read Shared2110.Through252.row11 false ((Shared2110.Readout.shift (2096+p.val+2*j)+3)/4)
    rw [shift]
  · have parity : (2096+p.val+2*j)%2≠0 := by omega
    rw [panelRough,ite_eq_right even,ite_eq_right parity]
    have shift : (Shared2109.Readout.shift (2096+p.val+2*j)+3)/4=6-j := by
      unfold Shared2109.Readout.shift AnchoredSeed.offset
      omega
    change scale-read Shared2109.Through252.row11 false (6-j) =
      scale-read Shared2109.Through252.row11 false ((Shared2109.Readout.shift (2096+p.val+2*j)+3)/4)
    rw [shift]

theorem gross_from_panel_growth (phase : Fin 2) {j : ℕ} (room : j ≤ grossPhaseSteps phase) :
    let Y := 1025+j
    let J := 2097+phase.val+2*j
    ((panelRough phase 0+j*panelGrowth phase:ℕ):ℝ)*(3*Y-J:ℕ)-2*Y ≤
      (Y:ℝ)*(panelRough phase j*FineD9.initialWord J Y/scale:ℕ) := by
  have cap : panelRough phase j ≤ scale := by unfold panelRough; split <;> exact Nat.sub_le ..
  exact gross_cleared_of_steps (panelRough phase)
    (fun q inside => checked_rough_steps phase ⟨q,inside⟩) room cap (by omega)

#print axioms initial_rough
#print axioms rough_grows
#print axioms panel_rough_eq
#print axioms gross_from_panel_growth

end OppermannP2.AdaptiveD9CompactBand2096Through2110
