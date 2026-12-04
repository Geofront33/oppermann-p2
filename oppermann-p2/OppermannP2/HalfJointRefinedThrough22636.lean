import OppermannP2.HalfJointRefinedThrough22376
import OppermannP2.HalfJointRefinedRows22376To22456
import OppermannP2.HalfJointRefinedRows22456To22520
import OppermannP2.HalfJointRefinedRows22520To22584
import OppermannP2.HalfJointRefinedRows22584To22636

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem refined_through_22636 (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 13000 22636 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^22376
  · exact refined_through_22376 theta root ⟨row.1,earlier⟩
  by_cases before22396 : (n+1)^128 ≤ 2^22396
  · exact RefinedRows.Row22376.certified theta root ⟨(lt_of_not_ge earlier).le,before22396⟩
  by_cases before22416 : (n+1)^128 ≤ 2^22416
  · exact RefinedRows.Row22396.certified theta root ⟨(lt_of_not_ge before22396).le,before22416⟩
  by_cases before22436 : (n+1)^128 ≤ 2^22436
  · exact RefinedRows.Row22416.certified theta root ⟨(lt_of_not_ge before22416).le,before22436⟩
  by_cases before22456 : (n+1)^128 ≤ 2^22456
  · exact RefinedRows.Row22436.certified theta root ⟨(lt_of_not_ge before22436).le,before22456⟩
  by_cases before22472 : (n+1)^128 ≤ 2^22472
  · exact RefinedRows.Row22456.certified theta root ⟨(lt_of_not_ge before22456).le,before22472⟩
  by_cases before22488 : (n+1)^128 ≤ 2^22488
  · exact RefinedRows.Row22472.certified theta root ⟨(lt_of_not_ge before22472).le,before22488⟩
  by_cases before22504 : (n+1)^128 ≤ 2^22504
  · exact RefinedRows.Row22488.certified theta root ⟨(lt_of_not_ge before22488).le,before22504⟩
  by_cases before22520 : (n+1)^128 ≤ 2^22520
  · exact RefinedRows.Row22504.certified theta root ⟨(lt_of_not_ge before22504).le,before22520⟩
  by_cases before22536 : (n+1)^128 ≤ 2^22536
  · exact RefinedRows.Row22520.certified theta root ⟨(lt_of_not_ge before22520).le,before22536⟩
  by_cases before22552 : (n+1)^128 ≤ 2^22552
  · exact RefinedRows.Row22536.certified theta root ⟨(lt_of_not_ge before22536).le,before22552⟩
  by_cases before22568 : (n+1)^128 ≤ 2^22568
  · exact RefinedRows.Row22552.certified theta root ⟨(lt_of_not_ge before22552).le,before22568⟩
  by_cases before22584 : (n+1)^128 ≤ 2^22584
  · exact RefinedRows.Row22568.certified theta root ⟨(lt_of_not_ge before22568).le,before22584⟩
  by_cases before22600 : (n+1)^128 ≤ 2^22600
  · exact RefinedRows.Row22584.certified theta root ⟨(lt_of_not_ge before22584).le,before22600⟩
  by_cases before22612 : (n+1)^128 ≤ 2^22612
  · exact RefinedRows.Row22600.certified theta root ⟨(lt_of_not_ge before22600).le,before22612⟩
  by_cases before22624 : (n+1)^128 ≤ 2^22624
  · exact RefinedRows.Row22612.certified theta root ⟨(lt_of_not_ge before22612).le,before22624⟩
  exact RefinedRows.Row22624.certified theta root ⟨(lt_of_not_ge before22624).le,row.2⟩

#print axioms refined_through_22636

end OppermannP2.HalfJoint
