import OppermannP2.Analytic.AdaptiveD9CompactBand2008Through2021.Endpoint
import OppermannP2.Analytic.AdaptiveD9CompactBand2008Through2021.PackedPowers

/-! One signed analytic chord on each parity, with different terminal
ordinals for an odd number of height cells. -/

namespace OppermannP2.AdaptiveD9CompactBand2008Through2021

set_option Elab.async false
set_option maxHeartbeats 0

noncomputable section

def parityLength (p : Fin 2) : ℕ := 7-p.val

def liftParity (p : Fin 2) (j : Fin (parityLength p)) : Fin 13 :=
  ⟨p.val+2*j.val,by have lp := p.isLt; have lj := j.isLt; unfold parityLength at lj; omega⟩

abbrev firstOrdinal (p : Fin 2) : Fin (parityLength p) := ⟨0,by have hp := p.isLt; unfold parityLength; omega⟩

def terminalOrdinal (p : Fin 2) : Fin (parityLength p) :=
  ⟨6-p.val,by have hp := p.isLt; unfold parityLength; omega⟩

theorem parity_parameters (p : Fin 2) (j : Fin (parityLength p)) :
    localHeight (liftParity p j)=2008+p.val+2*j.val ∧ trim (liftParity p j)=983+j.val := by
  have hp := p.isLt
  change 2008+(p.val+2*j.val)=2008+p.val+2*j.val ∧ 983+(p.val+2*j.val)/2=983+j.val
  omega

private theorem phase_mod (p : Fin 2) (j : Fin (parityLength p)) : localHeight (liftParity p j)%2=p.val := by
  have hp := p.isLt
  rw [(parity_parameters p j).1]
  omega

private theorem chord_at_parity (p : Fin 2) (j : Fin (parityLength p)) :
    let r := (j.val:ℝ)/(terminalOrdinal p).val
    analyticChord (liftParity p j)=
      (1-r)*analyticChord (liftParity p (firstOrdinal p))+r*analyticChord (liftParity p (terminalOrdinal p)) := by
  simp only [analyticChord,phase_mod,(parity_parameters p j).2,
    (parity_parameters p (firstOrdinal p)).2,(parity_parameters p (terminalOrdinal p)).2]
  fin_cases p <;> push_cast <;> norm_num [terminalOrdinal]

theorem analytic_chord_of_four_endpoints (model : Fin 2→ℝ→ℝ)
    (convex : ∀ p, ConvexOn ℝ (Set.Ici 0) (model p))
    (left : ∀ p, model p 0 ≤ analyticChord (liftParity p (firstOrdinal p)))
    (right : ∀ p, model p (2*(terminalOrdinal p).val) ≤ analyticChord (liftParity p (terminalOrdinal p)))
    (p : Fin 2) (j : Fin (parityLength p)) : model p (2*j.val) ≤ analyticChord (liftParity p j) := by
  let t := terminalOrdinal p
  let r := (j.val:ℝ)/t.val
  have hp := p.isLt
  have hj := j.isLt
  have finish : 0<t.val := by dsimp [t,terminalOrdinal]; omega
  have before : j.val≤t.val := by dsimp [t,terminalOrdinal]; unfold parityLength at hj; omega
  have finishR : 0<(t.val:ℝ) := by exact_mod_cast finish
  have beforeR : (j.val:ℝ)≤t.val := by exact_mod_cast before
  have rp : 0≤r := by dsimp [r]; positivity
  have rm : 0≤1-r := sub_nonneg.mpr ((div_le_one₀ finishR).mpr beforeR)
  have total : (1-r)+r=1 := by ring
  have mid : (1-r)*(0:ℝ)+r*(2*t.val)=2*j.val := by dsimp [r]; field_simp [finishR.ne']; ring
  have chord := (convex p).2 (show (0:ℝ) ∈ Set.Ici 0 by simp)
    (show (2*t.val:ℝ) ∈ Set.Ici 0 by apply Set.mem_Ici.mpr; positivity) rm rp total
  simp only [smul_eq_mul,mid] at chord
  exact chord.trans ((add_le_add (mul_le_mul_of_nonneg_left (left p) rm)
    (mul_le_mul_of_nonneg_left (right p) rp)).trans_eq (chord_at_parity p j).symm)

theorem of_four_endpoints (model : Fin 2→ℝ→ℝ) (slack : ℕ) (budget : slack≤182999999)
    (convex : ∀ p, ConvexOn ℝ (Set.Ici 0) (model p))
    (left : ∀ p, model p 0 ≤ analyticChord (liftParity p (firstOrdinal p)))
    (right : ∀ p, model p (2*(terminalOrdinal p).val) ≤ analyticChord (liftParity p (terminalOrdinal p)))
    (interior : ∀ (p : Fin 2) (j : Fin (parityLength p)),
      let k := liftParity p j
      (trim k:ℝ)*((analyticMarkedFor packedPower k:ℝ)-analyticCredit k) ≤ model p (2*j.val)+(trim k:ℝ)*slack)
    {n : ℕ} (lo : 2^2008 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^2021) : HoldsAt n := by
  apply of_analytic_chord_with_slack packedPower packedPower_certified slack budget _ lo hi
  intro k
  let p : Fin 2 := ⟨k.val%2,by omega⟩
  let j : Fin (parityLength p) := ⟨k.val/2,by dsimp [parityLength,p]; omega⟩
  have index : liftParity p j=k := by apply Fin.ext; dsimp [liftParity,p,j]; omega
  have bound := (interior p j).trans (add_le_add_left
    (analytic_chord_of_four_endpoints model convex left right p j) _)
  simpa only [index,mul_comm (trim k:ℝ) (slack:ℝ)] using bound

#print axioms analytic_chord_of_four_endpoints
#print axioms of_four_endpoints

end
end OppermannP2.AdaptiveD9CompactBand2008Through2021
