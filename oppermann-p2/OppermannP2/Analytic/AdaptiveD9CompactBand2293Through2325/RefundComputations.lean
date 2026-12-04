import OppermannP2.Analytic.AdaptiveD9CompactBand2293Through2325.RefundChord

namespace OppermannP2.AdaptiveD9CompactBand2293Through2325

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

open Finset BrunBudget

noncomputable section

private def rawPairWord (phase : Fin 2) (j : Fin (parityLength phase)) (i : ℕ) : ℤ :=
  let k := liftParity phase j
  let c := choiceData[i]!
  let Y := trim k
  let expr := pairExpressionFor i c
  let w := (expr.fastEval (localHeight k)).getD 0
  signedPairWord
    ((univ:Finset AdaptiveD9CompactPairCredit.RefundSlice).filter
      (fun s => pairSliceSelected phase i (AdaptiveD9CompactPairCredit.sliceCode s)))
    (AdaptiveD9CompactPairCredit.sliceMass 239 c.p c.q c.error)
    (AdaptiveD9CompactPairCredit.sliceWeight (localHeight k+1) Y c.p c.q)
    AdaptiveD9CompactPairCredit.sliceDenominator w Y

def pairEndpointPart (phase : Fin 2) (j : Fin (parityLength phase)) (start count : ℕ) : ℤ :=
  ∑ i∈Ico start (start+count), rawPairWord phase j i

theorem pairEndpoint_whole (phase : Fin 2) (j : Fin (parityLength phase)) : pairEndpointPart phase j 0 392=analyticPairWord phase j := by
  unfold pairEndpointPart analyticPairWord
  rw [show Ico (0:ℕ) (0+392)=range 392 by ext i; simp]
  rw [←Fin.sum_univ_eq_sum_range (rawPairWord phase j)]
  rfl

theorem pairEndpoint_split (phase : Fin 2) (j : Fin (parityLength phase)) (start first rest : ℕ) :
    pairEndpointPart phase j start (first+rest) = pairEndpointPart phase j start first+pairEndpointPart phase j (start+first) rest := by
  unfold pairEndpointPart
  simpa only [Nat.add_assoc] using (sum_Ico_consecutive (rawPairWord phase j) (Nat.le_add_right start first)
    (Nat.le_add_right (start+first) rest)).symm


end

end OppermannP2.AdaptiveD9CompactBand2293Through2325
