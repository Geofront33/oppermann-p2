import OppermannP2.Analytic.D9CoarseScaled1014Wide
import OppermannP2.Analytic.D9CoarseScaled1026Wide
import OppermannP2.Analytic.D9CoarseScaled1037Wide
import OppermannP2.Analytic.D9CoarseScaled1048Wide
import OppermannP2.Analytic.D9CoarseScaled1058Wide
import OppermannP2.Analytic.D9CoarseScaled1067Wide

/-! Join six adjacent wide D9 bands at the common cutoff 374. -/

namespace OppermannP2.D9Terminal

theorem verified_1014_through1075 {n : ℕ} (lo : 2^1014 ≤ (n+1)^2-1)
    (hi : (n+1)^2-1 < 2^1075) : HoldsAt n := by
  by_cases before1026 : (n+1)^2-1 < 2^1026
  · exact H1014Wide.verified_through1026 lo before1026
  by_cases before1037 : (n+1)^2-1 < 2^1037
  · exact H1026Wide.verified_through1037 (le_of_not_gt before1026) before1037
  by_cases before1048 : (n+1)^2-1 < 2^1048
  · exact H1037Wide.verified_through1048 (le_of_not_gt before1037) before1048
  by_cases before1058 : (n+1)^2-1 < 2^1058
  · exact H1048Wide.verified_through1058 (le_of_not_gt before1048) before1058
  by_cases before1067 : (n+1)^2-1 < 2^1067
  · exact H1058Wide.verified_through1067 (le_of_not_gt before1058) before1067
  exact H1067Wide.verified_through1075 (le_of_not_gt before1067) hi

#print axioms verified_1014_through1075

end OppermannP2.D9Terminal
