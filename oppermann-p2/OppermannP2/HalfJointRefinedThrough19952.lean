import OppermannP2.HalfJointRefinedThrough18888
import OppermannP2.HalfJointRefinedRows18888To19268
import OppermannP2.HalfJointRefinedRows19268To19624
import OppermannP2.HalfJointRefinedRows19624To19952

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem refined_through_19952 (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 13000 19952 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^18888
  · exact refined_through_18888 theta root ⟨row.1,earlier⟩
  by_cases before18984 : (n+1)^128 ≤ 2^18984
  · exact RefinedRows.Row18888.certified theta root ⟨(lt_of_not_ge earlier).le,before18984⟩
  by_cases before19080 : (n+1)^128 ≤ 2^19080
  · exact RefinedRows.Row18984.certified theta root ⟨(lt_of_not_ge before18984).le,before19080⟩
  by_cases before19176 : (n+1)^128 ≤ 2^19176
  · exact RefinedRows.Row19080.certified theta root ⟨(lt_of_not_ge before19080).le,before19176⟩
  by_cases before19268 : (n+1)^128 ≤ 2^19268
  · exact RefinedRows.Row19176.certified theta root ⟨(lt_of_not_ge before19176).le,before19268⟩
  by_cases before19360 : (n+1)^128 ≤ 2^19360
  · exact RefinedRows.Row19268.certified theta root ⟨(lt_of_not_ge before19268).le,before19360⟩
  by_cases before19448 : (n+1)^128 ≤ 2^19448
  · exact RefinedRows.Row19360.certified theta root ⟨(lt_of_not_ge before19360).le,before19448⟩
  by_cases before19536 : (n+1)^128 ≤ 2^19536
  · exact RefinedRows.Row19448.certified theta root ⟨(lt_of_not_ge before19448).le,before19536⟩
  by_cases before19624 : (n+1)^128 ≤ 2^19624
  · exact RefinedRows.Row19536.certified theta root ⟨(lt_of_not_ge before19536).le,before19624⟩
  by_cases before19708 : (n+1)^128 ≤ 2^19708
  · exact RefinedRows.Row19624.certified theta root ⟨(lt_of_not_ge before19624).le,before19708⟩
  by_cases before19792 : (n+1)^128 ≤ 2^19792
  · exact RefinedRows.Row19708.certified theta root ⟨(lt_of_not_ge before19708).le,before19792⟩
  by_cases before19872 : (n+1)^128 ≤ 2^19872
  · exact RefinedRows.Row19792.certified theta root ⟨(lt_of_not_ge before19792).le,before19872⟩
  exact RefinedRows.Row19872.certified theta root ⟨(lt_of_not_ge before19872).le,row.2⟩

#print axioms refined_through_19952

end OppermannP2.HalfJoint
