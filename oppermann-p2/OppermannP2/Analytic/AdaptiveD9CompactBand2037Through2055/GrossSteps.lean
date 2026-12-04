import OppermannP2.Analytic.AdaptiveD9CompactD3.Shared2054.Readout
import OppermannP2.Analytic.AdaptiveD9CompactD3.Shared2055.Readout
import OppermannP2.Analytic.AdaptiveD9BandGrossGrowth

/-! Two rough-mass slopes from the shared physical tables. The parity
index is relative to height 2037. -/

namespace OppermannP2.AdaptiveD9CompactBand2037Through2055

open HalfTable (scale)
open HalfTable.Packed (read)
open HalfTable.Packed.AdaptiveD9CompactD3
open AdaptiveD9BandPhysical (gross_cleared_of_steps rough_lower_of_steps)

set_option Elab.async false
set_option maxHeartbeats 0

noncomputable def panelRough (phase : Fin 2) (j : ℕ) : ℕ :=
  if phase.val=0 then scale-read Shared2055.Through252.row5 false (9-j)
  else scale-read Shared2054.Through252.row5 false (8-j)

def panelGrowth (phase : Fin 2) : ℕ :=
  if phase.val=0 then 99760916 else 99100314

theorem initial_rough (phase : Fin 2) :
    panelRough phase 0 = if phase.val=0 then 8788137571749 else 8788192468445 := by
  fin_cases phase <;> decide +kernel

private theorem checked_rough_steps : ∀ (phase : Fin 2) (j : Fin 8),
    panelRough phase j.val+panelGrowth phase ≤ panelRough phase (j.val+1) := by
  decide +kernel

theorem rough_grows (phase : Fin 2) {j : ℕ} (room : j ≤ 8) :
    panelRough phase 0+j*panelGrowth phase ≤ panelRough phase j :=
  rough_lower_of_steps (panelRough phase) (fun q inside => checked_rough_steps phase ⟨q,inside⟩) j room

theorem panel_rough_eq (phase : Fin 2) {j : ℕ} (room : j ≤ 8) :
    let a := 2037+phase.val+2*j
    panelRough phase j=scale-
      if a%2=0 then Shared2054.Through252.tables 198 false (Shared2054.Readout.shift a)
      else Shared2055.Through252.tables 198 false (Shared2055.Readout.shift a) := by
  dsimp only
  have phaseFit := phase.isLt
  by_cases odd : phase.val=0
  · have mod_odd : (2037+phase.val+2*j)%2≠0 := by omega
    rw [panelRough,ite_eq_left odd,ite_eq_right mod_odd]
    have shift : (Shared2055.Readout.shift (2037+phase.val+2*j)+3)/4=9-j := by
      unfold Shared2055.Readout.shift AnchoredSeed.offset
      omega
    change scale-read Shared2055.Through252.row5 false (9-j) =
      scale-read Shared2055.Through252.row5 false ((Shared2055.Readout.shift (2037+phase.val+2*j)+3)/4)
    rw [shift]
  · have mod_even : (2037+phase.val+2*j)%2=0 := by omega
    rw [panelRough,ite_eq_right odd,ite_eq_left mod_even]
    have shift : (Shared2054.Readout.shift (2037+phase.val+2*j)+3)/4=8-j := by
      unfold Shared2054.Readout.shift AnchoredSeed.offset
      omega
    change scale-read Shared2054.Through252.row5 false (8-j) =
      scale-read Shared2054.Through252.row5 false ((Shared2054.Readout.shift (2037+phase.val+2*j)+3)/4)
    rw [shift]

theorem gross_from_panel_growth (phase : Fin 2) {j : ℕ} (room : j ≤ 8) :
    let Y := 997+j
    let J := 2038+phase.val+2*j
    ((panelRough phase 0+j*panelGrowth phase:ℕ):ℝ)*(3*Y-J:ℕ)-2*Y ≤
      (Y:ℝ)*(panelRough phase j*FineD9.initialWord J Y/scale:ℕ) := by
  have cap : panelRough phase j ≤ scale := by unfold panelRough; split <;> exact Nat.sub_le ..
  exact gross_cleared_of_steps (panelRough phase)
    (fun q inside => checked_rough_steps phase ⟨q,inside⟩) room cap (by omega)

#print axioms initial_rough
#print axioms rough_grows
#print axioms panel_rough_eq
#print axioms gross_from_panel_growth

end OppermannP2.AdaptiveD9CompactBand2037Through2055
