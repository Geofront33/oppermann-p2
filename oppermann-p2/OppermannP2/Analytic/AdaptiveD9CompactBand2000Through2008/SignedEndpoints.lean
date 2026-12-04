import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.MarkedRounding
import OppermannP2.Analytic.AdaptiveD9CompactBand2000Through2008.AnalyticPairs

/-! The four endpoint checks can use signed integers. All intermediate
heights follow from the common convex net deduction and rounding budget. -/

namespace OppermannP2.AdaptiveD9CompactBand2000Through2008

set_option Elab.async false
set_option maxHeartbeats 0

noncomputable section

def signedEndpointCost (phase : Fin 2) (j : Fin 4) : ℤ :=
  let k := liftParity phase j
  (trim k:ℤ)*((analyticMarkedFor packedPower k:ℤ)-analyticPairWord phase j)

def signedNetModel (phase : Fin 2) (h : ℝ) : ℝ := markedModel phase h-analyticPairModel phase h

private theorem signedNetModel_convex (phase : Fin 2) : ConvexOn ℝ (Set.Ici 0) (signedNetModel phase) :=
  (markedModel_convex phase).sub (analyticPairModel_concave phase)

private theorem signedNetModel_le_word (phase : Fin 2) (j : Fin 4) :
    signedNetModel phase (2*j.val) ≤ (signedEndpointCost phase j:ℝ) := by
  have marks := (markedModel_between phase j).1
  have refund := analyticPairWord_le phase j
  unfold signedNetModel signedEndpointCost
  push_cast
  linarith only [marks,refund]

private theorem signedNetActual_le (phase : Fin 2) (j : Fin 4) :
    let k := liftParity phase j
    (trim k:ℝ)*((analyticMarkedFor packedPower k:ℝ)-analyticCredit k) ≤
      signedNetModel phase (2*j.val)+(trim k:ℝ)*37404780 := by
  let k := liftParity phase j
  have marks := (markedModel_between phase j).2
  have refund := analyticPairModel_le phase j
  have trim_eq : trim k=979+j.val := (parity_parameters phase j).2
  have trimNat : 888 ≤ trim k := by
    rw [trim_eq]
    exact (by decide : 888≤979).trans (Nat.le_add_right ..)
  have trimReal : (888:ℝ)≤trim k := by exact_mod_cast trimNat
  have slack := markedSlack_bound trimReal
  unfold signedNetModel
  linarith only [marks,refund,slack]

theorem of_four_signed_costs
    (leftEven : signedEndpointCost 0 0≤7968257952220533)
    (rightEven : signedEndpointCost 0 3≤7987181659104782)
    (leftOdd : signedEndpointCost 1 0≤7960635088951523)
    (rightOdd : signedEndpointCost 1 3≤7982160925990010)
    {n : ℕ} (lower : 2^2000≤(n^2+2*n)^4) (upper : (n^2+2*n)^4<2^2008) : HoldsAt n := by
  apply of_four_endpoints signedNetModel 37404780 (by decide) signedNetModel_convex ?_ ?_ signedNetActual_le lower upper
  · intro phase
    have bound := signedNetModel_le_word phase 0
    have typed : signedNetModel phase 0 ≤ (signedEndpointCost phase 0:ℝ) := by simpa only [Fin.val_zero,Nat.cast_zero,mul_zero] using bound
    apply typed.trans
    fin_cases phase
    · change (signedEndpointCost 0 0:ℝ) ≤ analyticChord (liftParity 0 0)
      have atEven : analyticChord (liftParity 0 0)=7968257952220533 := by norm_num [analyticChord,localHeight,trim,liftParity]
      rw [atEven]
      exact_mod_cast leftEven
    · change (signedEndpointCost 1 0:ℝ) ≤ analyticChord (liftParity 1 0)
      have atOdd : analyticChord (liftParity 1 0)=7960635088951523 := by norm_num [analyticChord,localHeight,trim,liftParity]
      rw [atOdd]
      exact_mod_cast leftOdd
  · intro phase
    have bound := signedNetModel_le_word phase 3
    have typed : signedNetModel phase 6 ≤ (signedEndpointCost phase 3:ℝ) := by
      have coordinate : 2*((3:Fin 4).val:ℝ)=6 := by norm_num
      rwa [coordinate] at bound
    apply typed.trans
    fin_cases phase
    · change (signedEndpointCost 0 3:ℝ) ≤ analyticChord (liftParity 0 3)
      have atEven : analyticChord (liftParity 0 3)=7987181659104782 := by norm_num [analyticChord,localHeight,trim,liftParity]
      rw [atEven]
      exact_mod_cast rightEven
    · change (signedEndpointCost 1 3:ℝ) ≤ analyticChord (liftParity 1 3)
      have atOdd : analyticChord (liftParity 1 3)=7982160925990010 := by norm_num [analyticChord,localHeight,trim,liftParity]
      rw [atOdd]
      exact_mod_cast rightOdd

#print axioms of_four_signed_costs

end
end OppermannP2.AdaptiveD9CompactBand2000Through2008
