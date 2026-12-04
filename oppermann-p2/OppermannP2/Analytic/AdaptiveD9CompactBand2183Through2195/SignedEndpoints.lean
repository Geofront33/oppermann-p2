import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.MarkedRounding
import OppermannP2.Analytic.AdaptiveD9CompactBand2183Through2195.AnalyticPairs

/-! The four endpoint checks can use signed integers. All intermediate
heights follow from the common convex net deduction and rounding budget. -/

namespace OppermannP2.AdaptiveD9CompactBand2183Through2195

set_option Elab.async false
set_option maxHeartbeats 0

noncomputable section

def signedEndpointCost (phase : Fin 2) (j : Fin (parityLength phase)) : ℤ :=
  let k := liftParity phase j
  (trim k:ℤ)*((analyticMarkedFor packedPower k:ℤ)-analyticPairWord phase j)

def signedNetModel (phase : Fin 2) (h : ℝ) : ℝ := markedModel phase h-analyticPairModel phase h

private theorem signedNetModel_convex (phase : Fin 2) : ConvexOn ℝ (Set.Ici 0) (signedNetModel phase) :=
  (markedModel_convex phase).sub (analyticPairModel_concave phase)

private theorem signedNetModel_le_word (phase : Fin 2) (j : Fin (parityLength phase)) :
    signedNetModel phase (2*j.val) ≤ (signedEndpointCost phase j:ℝ) := by
  have marks := (markedModel_between phase j).1
  have refund := analyticPairWord_le phase j
  unfold signedNetModel signedEndpointCost
  push_cast
  linarith only [marks,refund]

private theorem signedNetActual_le (phase : Fin 2) (j : Fin (parityLength phase)) :
    let k := liftParity phase j
    (trim k:ℝ)*((analyticMarkedFor packedPower k:ℝ)-analyticCredit k) ≤
      signedNetModel phase (2*j.val)+(trim k:ℝ)*60000000 := by
  let k := liftParity phase j
  have marks := (markedModel_between phase j).2
  have refund := analyticPairModel_le phase j
  have trim_eq : trim k=1068+j.val := (parity_parameters phase j).2
  have trimNat : 972 ≤ trim k := by
    rw [trim_eq]
    exact (by decide : 972≤1068).trans (Nat.le_add_right ..)
  have trimReal : (972:ℝ)≤trim k := by exact_mod_cast trimNat
  have slack := markedSlack_bound trimReal
  unfold signedNetModel
  linarith only [marks,refund,slack]

theorem of_four_signed_costs
    (leftEven : signedEndpointCost 0 (firstOrdinal 0) ≤ 8719657985612400)
    (rightEven : signedEndpointCost 0 (terminalOrdinal 0) ≤ 8764562010678642)
    (leftOdd : signedEndpointCost 1 (firstOrdinal 1) ≤ 8712903894068196)
    (rightOdd : signedEndpointCost 1 (terminalOrdinal 1) ≤ 8761193486900057)
    {n : ℕ} (lower : 2^2183 ≤ (n^2+2*n)^4) (upper : (n^2+2*n)^4 < 2^2195) : HoldsAt n := by
  apply of_four_endpoints signedNetModel 60000000 (by decide) signedNetModel_convex ?_ ?_ signedNetActual_le lower upper
  · intro phase
    have bound := signedNetModel_le_word phase (firstOrdinal phase)
    simp only [show (firstOrdinal phase).val=0 from rfl,Nat.cast_zero,mul_zero] at bound
    apply bound.trans
    fin_cases phase
    · change (signedEndpointCost 0 (firstOrdinal 0):ℝ) ≤ 8719657985612400
      exact_mod_cast leftEven
    · change (signedEndpointCost 1 (firstOrdinal 1):ℝ) ≤ 8712903894068196
      exact_mod_cast leftOdd
  · intro phase
    apply (signedNetModel_le_word phase (terminalOrdinal phase)).trans
    fin_cases phase
    · change (signedEndpointCost 0 (terminalOrdinal 0):ℝ) ≤ 8764562010678642
      exact_mod_cast rightEven
    · change (signedEndpointCost 1 (terminalOrdinal 1):ℝ) ≤ 8761193486900057
      exact_mod_cast rightOdd

#print axioms of_four_signed_costs

end
end OppermannP2.AdaptiveD9CompactBand2183Through2195
