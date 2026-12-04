import OppermannP2.Analytic.SchoenfeldBJSTail
import OppermannP2.Analytic.CompactThetaVerified

/-! The BJS input from the ordered compact reciprocal certificate and the checked analytic tail. -/

namespace OppermannP2.SchoenfeldUpstream

open Real Finset Chebyshev LegendreP2 DusartReduction ExplicitPrimeEstimates

abbrev CompactReciprocalBound : Prop :=
  ∀ a b : ℝ, 3268999 ≤ a → a ≤ b → b ≤ 2^28 → D b-D a ≤ 0.00005

abbrev CompactReciprocalExit : Prop :=
  ∀ a : ℝ, 3268999 ≤ a → a ≤ 2^28 → D (2^28)-D a ≤ 0.00001

theorem bjsProductRatio_of_compact_reciprocals (compact : CompactReciprocalBound)
    (anchor : CompactReciprocalExit) : BJSProductRatio := by
  intro P a b ha hab hp
  have exp_lower : (3268999:ℝ) < exp 15 := calc
    _ < (2.7182818283:ℝ)^15 := by norm_num
    _ ≤ (exp 1)^15 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _
    _ = _ := by rw [←exp_nat_mul]; norm_num
  have first := exp_lower.trans_le ha
  have a1 : 1<a := by linarith only [first]
  have aN : ((3000000:ℕ):ℝ)<a := by norm_num; linarith only [first]
  have rh := TailPrimeInputsRH.rh
  have cap : D b-D a ≤ 0.0000985 := by
    by_cases alarge : (2:ℝ)^28 ≤ a
    · exact bjs_reciprocal_above_compact rh alarge hab
    have asmall := (lt_of_not_ge alarge).le
    by_cases bsmall : b ≤ (2:ℝ)^28
    · exact (compact a b first.le hab bsmall).trans (by norm_num)
    have extension := bjs_reciprocal_from_compact_anchor rh (le_of_not_ge bsmall)
    linarith only [anchor a first.le asmall,extension]
  rw [show (1.0001:ℝ)=1+0.0001 by norm_num]
  refine product_ratio_of_difference P a1 hab (by decide) aN hp (by norm_num) cap ?_
  exact (by norm_num : _ ≤ 2*(0.0001:ℝ)/(0.0001+2)).trans
    (Real.le_log_one_add_of_nonneg (by norm_num))

theorem unbounded_of_compact_reciprocals (compact : CompactReciprocalBound)
    (anchor : CompactReciprocalExit) {n : ℕ} (hn : 199 ≤ n) (height : 8900 ≤ NestedConclusion.L n) : HoldsAt n := by
  have theta := CompactThetaCount.theta4
  have main := TailNestedMain.square_main_from_ratio theta (bjsProductRatio_of_compact_reciprocals compact anchor)
    (show (2:ℕ)≤n by omega) height
  have vol : 0≤NestedAssembly.volume n := by
    apply mul_nonneg (by positivity)
    exact (BlockSieve.V_pos (fun _ h => (Nat.mem_primesBelow.mp h).2)).le
  exact TailNestedFinal.unbounded_of_main hn height theta
    ((mul_le_mul_of_nonneg_right (by norm_num) vol).trans main)

#print axioms bjsProductRatio_of_compact_reciprocals
#print axioms unbounded_of_compact_reciprocals

end OppermannP2.SchoenfeldUpstream
