import OppermannP2.Analytic.AdaptiveD9CompactD3.Shared1979.Readout192
import OppermannP2.Analytic.AdaptiveD9CompactD3.Shared1980.Readout192
import OppermannP2.Analytic.AdaptiveD9BandGrossGrowth

/-! Two rough-mass slopes from the shared physical tables. The parity
index is relative to height 1976. -/

namespace OppermannP2.AdaptiveD9CompactBand1976Through1980

open HalfTable (scale)
open HalfTable.Packed (read)
open HalfTable.Packed.AdaptiveD9CompactD3
open AdaptiveD9BandPhysical (gross_cleared_of_steps rough_lower_of_steps)

set_option Elab.async false
set_option maxHeartbeats 0

noncomputable def panelRough (phase : Fin 2) (j : ℕ) : ℕ :=
  if phase.val=0 then scale-read Shared1980.Through193.row104 false (2-j)
  else scale-read Shared1979.Through193.row104 false (1-j)

def panelGrowth (phase : Fin 2) : ℕ :=
  if phase.val=0 then 111248683 else 110493092

theorem initial_rough (phase : Fin 2) :
    panelRough phase 0 = if phase.val=0 then 8788254300552 else 8788310119576 := by
  fin_cases phase <;> decide +kernel

private theorem checked_rough_steps : ∀ (phase : Fin 2) (j : Fin 1),
    panelRough phase j.val+panelGrowth phase ≤ panelRough phase (j.val+1) := by
  decide +kernel

theorem rough_grows (phase : Fin 2) {j : ℕ} (room : j ≤ 1) :
    panelRough phase 0+j*panelGrowth phase ≤ panelRough phase j :=
  rough_lower_of_steps (panelRough phase) (fun q inside => checked_rough_steps phase ⟨q,inside⟩) j room

set_option maxRecDepth 12000 in
theorem panel_rough_eq (phase : Fin 2) {j : ℕ} (room : j ≤ 1) :
    let a := 1976+phase.val+2*j
    panelRough phase j=scale-
      if a%2=0 then Shared1980.Readout192.tables 192 false (Shared1980.Readout.shift a)
      else Shared1979.Readout192.tables 192 false (Shared1979.Readout.shift a) := by
  dsimp only
  have phaseFit := phase.isLt
  by_cases first : phase.val=0
  · have mod_even : (1976+phase.val+2*j)%2=0 := by omega
    rw [panelRough,ite_eq_left first,ite_eq_left mod_even,Shared1980.Readout192.tables,ite_eq_left rfl]
    have shift : (Shared1980.Readout.shift (1976+phase.val+2*j)+3)/4=2-j := by
      unfold Shared1980.Readout.shift AnchoredSeed.offset
      omega
    change scale-read Shared1980.Through193.row104 false (2-j) =
      scale-read Shared1980.Through193.row104 false ((Shared1980.Readout.shift (1976+phase.val+2*j)+3)/4)
    rw [shift]
  · have mod_odd : (1976+phase.val+2*j)%2≠0 := by omega
    rw [panelRough,ite_eq_right first,ite_eq_right mod_odd,Shared1979.Readout192.tables,ite_eq_left rfl]
    have shift : (Shared1979.Readout.shift (1976+phase.val+2*j)+3)/4=1-j := by
      unfold Shared1979.Readout.shift AnchoredSeed.offset
      omega
    change scale-read Shared1979.Through193.row104 false (1-j) =
      scale-read Shared1979.Through193.row104 false ((Shared1979.Readout.shift (1976+phase.val+2*j)+3)/4)
    rw [shift]

theorem gross_from_panel_growth (phase : Fin 2) {j : ℕ} (room : j ≤ 1) :
    let Y := 968+j
    let J := 1977+phase.val+2*j
    ((panelRough phase 0+j*panelGrowth phase:ℕ):ℝ)*(3*Y-J:ℕ)-2*Y ≤
      (Y:ℝ)*(panelRough phase j*FineD9.initialWord J Y/scale:ℕ) := by
  have cap : panelRough phase j ≤ scale := by unfold panelRough; split <;> exact Nat.sub_le ..
  exact gross_cleared_of_steps (panelRough phase)
    (fun q inside => checked_rough_steps phase ⟨q,inside⟩) room cap (by omega)

#print axioms initial_rough
#print axioms rough_grows
#print axioms panel_rough_eq
#print axioms gross_from_panel_growth

end OppermannP2.AdaptiveD9CompactBand1976Through1980
