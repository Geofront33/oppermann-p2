import OppermannP2.HalfJointRefinedThrough22196
import OppermannP2.HalfJointRefinedRows22196To22292
import OppermannP2.HalfJointRefinedRows22292To22376

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem refined_through_22376 (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 13000 22376 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^22196
  · exact refined_through_22196 theta root ⟨row.1,earlier⟩
  by_cases before22220 : (n+1)^128 ≤ 2^22220
  · exact RefinedRows.Row22196.certified theta root ⟨(lt_of_not_ge earlier).le,before22220⟩
  by_cases before22244 : (n+1)^128 ≤ 2^22244
  · exact RefinedRows.Row22220.certified theta root ⟨(lt_of_not_ge before22220).le,before22244⟩
  by_cases before22268 : (n+1)^128 ≤ 2^22268
  · exact RefinedRows.Row22244.certified theta root ⟨(lt_of_not_ge before22244).le,before22268⟩
  by_cases before22292 : (n+1)^128 ≤ 2^22292
  · exact RefinedRows.Row22268.certified theta root ⟨(lt_of_not_ge before22268).le,before22292⟩
  by_cases before22316 : (n+1)^128 ≤ 2^22316
  · exact RefinedRows.Row22292.certified theta root ⟨(lt_of_not_ge before22292).le,before22316⟩
  by_cases before22336 : (n+1)^128 ≤ 2^22336
  · exact RefinedRows.Row22316.certified theta root ⟨(lt_of_not_ge before22316).le,before22336⟩
  by_cases before22356 : (n+1)^128 ≤ 2^22356
  · exact RefinedRows.Row22336.certified theta root ⟨(lt_of_not_ge before22336).le,before22356⟩
  exact RefinedRows.Row22356.certified theta root ⟨(lt_of_not_ge before22356).le,row.2⟩

#print axioms refined_through_22376

end OppermannP2.HalfJoint
