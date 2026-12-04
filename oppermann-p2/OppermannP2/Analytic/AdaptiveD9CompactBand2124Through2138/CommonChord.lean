import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.Endpoint
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.PackedPowers

/-! The two parity axes and their common convex endpoint test. -/

namespace OppermannP2.AdaptiveD9CompactBand2124Through2138

set_option Elab.async false
set_option maxHeartbeats 0

open AdaptiveD9BandAxes

noncomputable section

abbrev parityLength := axisLength 14
abbrev liftParity (p : Fin 2) (j : Fin (parityLength p)) : Fin 14 := lift p j
abbrev firstOrdinal (p : Fin 2) : Fin (parityLength p) := first (by decide : 4 ≤ 14) p
abbrev terminalOrdinal (p : Fin 2) : Fin (parityLength p) := last (by decide : 4 ≤ 14) p

theorem parity_parameters (p : Fin 2) (j : Fin (parityLength p)) :
    localHeight (liftParity p j)=2124+p.val+2*j.val ∧ trim (liftParity p j)=1039+j.val :=
  coordinates 2124 1039 p j

theorem of_four_endpoints (model : Fin 2→ℝ→ℝ) (slack : ℕ) (budget : slack≤4553492026)
    (convex : ∀ p, ConvexOn ℝ (Set.Ici 0) (model p))
    (left : ∀ p, model p 0 ≤ firstSignedCost p)
    (right : ∀ p, model p (2*(terminalOrdinal p).val) ≤ lastSignedCost p)
    (interior : ∀ (p : Fin 2) (j : Fin (parityLength p)),
      let k := liftParity p j
      (trim k:ℝ)*((analyticMarkedFor packedPower k:ℝ)-analyticCredit k) ≤ model p (2*j.val)+(trim k:ℝ)*slack)
    {n : ℕ} (lo : 2^2124 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^2138) : HoldsAt n := by
  apply of_analytic_chord_with_slack packedPower packedPower_certified slack budget _ lo hi
  intro k
  have bound := (interior (phase k) (ordinal k)).trans (add_le_add_left
    (analyticModel_le_paidChord model convex left right (phase k) (ordinal k)) _)
  simpa only [liftParity,lift_ordinal,analyticChord,mul_comm (trim k:ℝ) (slack:ℝ)] using bound

#print axioms of_four_endpoints

end
end OppermannP2.AdaptiveD9CompactBand2124Through2138
