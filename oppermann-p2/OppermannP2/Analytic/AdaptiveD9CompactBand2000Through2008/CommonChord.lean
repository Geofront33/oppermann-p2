import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.Endpoint
import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.PackedPowers

/-! A single convex net cost on each parity reduces the analytic check to
four endpoints and a uniform allowance for directed rounding. -/

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0

noncomputable section

def liftParity (phase : Fin 2) (j : Fin 4) : Fin 8 := ⟨phase.val+2*j.val,by omega⟩

theorem parity_parameters (phase : Fin 2) (j : Fin 4) :
    localHeight (liftParity phase j)=2000+phase.val+2*j.val ∧ trim (liftParity phase j)=979+j.val := by
  change 2000+(phase.val+2*j.val)=2000+phase.val+2*j.val ∧ 979+(phase.val+2*j.val)/2=979+j.val
  omega

private theorem chord_at_parity (phase : Fin 2) (j : Fin 4) :
    analyticChord (liftParity phase j)=
      (1-(j.val:ℝ)/3)*analyticChord (liftParity phase 0)+(j.val:ℝ)/3*analyticChord (liftParity phase 3) := by
  simp only [analyticChord,(parity_parameters phase j).1,(parity_parameters phase j).2,
    (parity_parameters phase 0).1,(parity_parameters phase 0).2,
    (parity_parameters phase 3).1,(parity_parameters phase 3).2]
  have residue (i : Fin 4) : (2000+phase.val+2*i.val)%2=phase.val := by omega
  simp only [residue]
  split <;> push_cast <;> norm_num

theorem analytic_chord_of_four_endpoints (model : Fin 2→ℝ→ℝ)
    (convex : ∀ phase, ConvexOn ℝ (Set.Ici 0) (model phase))
    (left : ∀ phase, model phase 0 ≤ analyticChord (liftParity phase 0))
    (right : ∀ phase, model phase 6 ≤ analyticChord (liftParity phase 3))
    (phase : Fin 2) (j : Fin 4) : model phase (2*j.val) ≤ analyticChord (liftParity phase j) := by
  let x : ℝ := (j.val:ℝ)/3
  have jmax : (j.val:ℝ)≤3 := by exact_mod_cast (show j.val≤3 by omega)
  have xp : 0≤x := by unfold x; positivity
  have xm : 0≤1-x := by unfold x; linarith
  have total : (1-x)+x=1 := by ring
  have mid : (1-x)*(0:ℝ)+x*6=2*j.val := by unfold x; ring
  have chord := (convex phase).2 (show (0:ℝ) ∈ Set.Ici 0 by simp)
    (show (6:ℝ) ∈ Set.Ici 0 by norm_num) xm xp total
  simp only [smul_eq_mul,mid] at chord
  exact chord.trans ((add_le_add (mul_le_mul_of_nonneg_left (left phase) xm)
    (mul_le_mul_of_nonneg_left (right phase) xp)).trans_eq (chord_at_parity phase j).symm)

theorem of_four_endpoints (model : Fin 2→ℝ→ℝ) (slack : ℕ) (budget : slack≤59769160)
    (convex : ∀ p, ConvexOn ℝ (Set.Ici 0) (model p))
    (left : ∀ p, model p 0 ≤ analyticChord (liftParity p 0))
    (right : ∀ p, model p 6 ≤ analyticChord (liftParity p 3))
    (interior : ∀ (p : Fin 2) (j : Fin 4),
      let k := liftParity p j
      (trim k:ℝ)*((analyticMarkedFor packedPower k:ℝ)-analyticCredit k) ≤ model p (2*j.val)+(trim k:ℝ)*slack)
    {n : ℕ} (lo : 2^2000 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^2008) : HoldsAt n := by
  apply of_analytic_chord_with_slack packedPower packedPower_certified slack budget _ lo hi
  intro k
  let p : Fin 2 := ⟨k.val%2,by omega⟩
  let j : Fin 4 := ⟨k.val/2,by omega⟩
  have index : liftParity p j=k := by apply Fin.ext; dsimp [liftParity,p,j]; omega
  have bound := (interior p j).trans (add_le_add_left
    (analytic_chord_of_four_endpoints model convex left right p j) _)
  simpa only [index,mul_comm (trim k:ℝ) (slack:ℝ)] using bound

#print axioms analytic_chord_of_four_endpoints
#print axioms of_four_endpoints

end
end OppermannP2.AdaptiveD9CompactBand2000Through2008
