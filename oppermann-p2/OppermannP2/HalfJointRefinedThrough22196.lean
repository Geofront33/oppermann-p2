import OppermannP2.HalfJointRefinedThrough22016
import OppermannP2.HalfJointRefinedRows22016To22128
import OppermannP2.HalfJointRefinedRows22128To22196

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem refined_through_22196 (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 13000 22196 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^22016
  · exact refined_through_22016 theta root ⟨row.1,earlier⟩
  by_cases before22044 : (n+1)^128 ≤ 2^22044
  · exact RefinedRows.Row22016.certified theta root ⟨(lt_of_not_ge earlier).le,before22044⟩
  by_cases before22072 : (n+1)^128 ≤ 2^22072
  · exact RefinedRows.Row22044.certified theta root ⟨(lt_of_not_ge before22044).le,before22072⟩
  by_cases before22100 : (n+1)^128 ≤ 2^22100
  · exact RefinedRows.Row22072.certified theta root ⟨(lt_of_not_ge before22072).le,before22100⟩
  by_cases before22128 : (n+1)^128 ≤ 2^22128
  · exact RefinedRows.Row22100.certified theta root ⟨(lt_of_not_ge before22100).le,before22128⟩
  by_cases before22156 : (n+1)^128 ≤ 2^22156
  · exact RefinedRows.Row22128.certified theta root ⟨(lt_of_not_ge before22128).le,before22156⟩
  by_cases before22180 : (n+1)^128 ≤ 2^22180
  · exact RefinedRows.Row22156.certified theta root ⟨(lt_of_not_ge before22156).le,before22180⟩
  exact RefinedRows.Row22180.certified theta root ⟨(lt_of_not_ge before22180).le,row.2⟩

#print axioms refined_through_22196

end OppermannP2.HalfJoint
