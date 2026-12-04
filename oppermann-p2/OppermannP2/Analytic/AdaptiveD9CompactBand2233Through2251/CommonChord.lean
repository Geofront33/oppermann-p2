import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.Endpoint
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.PackedPowers

/-! The two parity axes and their common convex endpoint test. -/

namespace OppermannP2.AdaptiveD9CompactBand2233Through2251

set_option Elab.async false
set_option maxHeartbeats 0

open AdaptiveD9BandAxes

noncomputable section

abbrev parityLength := axisLength 18
abbrev liftParity (p : Fin 2) (j : Fin (parityLength p)) : Fin 18 := lift p j
abbrev firstOrdinal (p : Fin 2) : Fin (parityLength p) := first (by decide : 4 ≤ 18) p
abbrev terminalOrdinal (p : Fin 2) : Fin (parityLength p) := last (by decide : 4 ≤ 18) p

theorem parity_parameters (p : Fin 2) (j : Fin (parityLength p)) :
    localHeight (liftParity p j)=2233+p.val+2*j.val ∧ trim (liftParity p j)=1091+j.val :=
  coordinates 2233 1091 p j

theorem of_four_endpoints (model : Fin 2→ℝ→ℝ) (slack : ℕ) (budget : slack≤1744985348)
    (convex : ∀ p, ConvexOn ℝ (Set.Ici 0) (model p))
    (left : ∀ p, model p 0 ≤ firstSignedCost p)
    (right : ∀ p, model p (2*(terminalOrdinal p).val) ≤ lastSignedCost p)
    (interior : ∀ (p : Fin 2) (j : Fin (parityLength p)),
      let k := liftParity p j
      (trim k:ℝ)*((analyticMarkedFor packedPower k:ℝ)-analyticCredit k) ≤ model p (2*j.val)+(trim k:ℝ)*slack)
    {n : ℕ} (lo : 2^2233 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^2251) : HoldsAt n := by
  apply of_analytic_chord_with_slack packedPower packedPower_certified slack budget _ lo hi
  intro k
  have bound := (interior (phase k) (ordinal k)).trans (add_le_add_left
    (analyticModel_le_paidChord model convex left right (phase k) (ordinal k)) _)
  simpa only [liftParity,lift_ordinal,analyticChord,mul_comm (trim k:ℝ) (slack:ℝ)] using bound

#print axioms of_four_endpoints

end
end OppermannP2.AdaptiveD9CompactBand2233Through2251
