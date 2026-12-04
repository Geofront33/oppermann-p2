import OppermannP2.Analytic.CompactThetaCertificate.Stage0141

namespace OppermannP2.CompactThetaCount

open Real Chebyshev

/-- The checked quartic error bound across the compact middle range. -/
theorem quartic_compact {x : ℝ} (lo : 10000019 ≤ x) (hi : x ≤ (2:ℝ)^28) :
    |theta x-x| ≤ 151.3*x/(log x)^4 := by
  have terminal : (2:ℝ)^28 < (compact0141_3.point : ℝ) := by norm_num [compact0141_3]
  exact quartic_of_relative ((by norm_num : (1:ℝ) < 10000019).trans_le lo) hi
    (compact0141_3_valid.2 x lo (hi.trans_lt terminal))

#print axioms quartic_compact

end OppermannP2.CompactThetaCount
