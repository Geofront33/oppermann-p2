import OppermannP2.HalfJointRefinedThrough17096
import OppermannP2.HalfJointRefinedRows17096To17580
import OppermannP2.HalfJointRefinedRows17580To18040
import OppermannP2.HalfJointRefinedRows18040To18476
import OppermannP2.HalfJointRefinedRows18476To18888

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem refined_through_18888 (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 13000 18888 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^17096
  · exact refined_through_17096 theta root ⟨row.1,earlier⟩
  by_cases before17220 : (n+1)^128 ≤ 2^17220
  · exact RefinedRows.Row17096.certified theta root ⟨(lt_of_not_ge earlier).le,before17220⟩
  by_cases before17340 : (n+1)^128 ≤ 2^17340
  · exact RefinedRows.Row17220.certified theta root ⟨(lt_of_not_ge before17220).le,before17340⟩
  by_cases before17460 : (n+1)^128 ≤ 2^17460
  · exact RefinedRows.Row17340.certified theta root ⟨(lt_of_not_ge before17340).le,before17460⟩
  by_cases before17580 : (n+1)^128 ≤ 2^17580
  · exact RefinedRows.Row17460.certified theta root ⟨(lt_of_not_ge before17460).le,before17580⟩
  by_cases before17696 : (n+1)^128 ≤ 2^17696
  · exact RefinedRows.Row17580.certified theta root ⟨(lt_of_not_ge before17580).le,before17696⟩
  by_cases before17812 : (n+1)^128 ≤ 2^17812
  · exact RefinedRows.Row17696.certified theta root ⟨(lt_of_not_ge before17696).le,before17812⟩
  by_cases before17928 : (n+1)^128 ≤ 2^17928
  · exact RefinedRows.Row17812.certified theta root ⟨(lt_of_not_ge before17812).le,before17928⟩
  by_cases before18040 : (n+1)^128 ≤ 2^18040
  · exact RefinedRows.Row17928.certified theta root ⟨(lt_of_not_ge before17928).le,before18040⟩
  by_cases before18152 : (n+1)^128 ≤ 2^18152
  · exact RefinedRows.Row18040.certified theta root ⟨(lt_of_not_ge before18040).le,before18152⟩
  by_cases before18260 : (n+1)^128 ≤ 2^18260
  · exact RefinedRows.Row18152.certified theta root ⟨(lt_of_not_ge before18152).le,before18260⟩
  by_cases before18368 : (n+1)^128 ≤ 2^18368
  · exact RefinedRows.Row18260.certified theta root ⟨(lt_of_not_ge before18260).le,before18368⟩
  by_cases before18476 : (n+1)^128 ≤ 2^18476
  · exact RefinedRows.Row18368.certified theta root ⟨(lt_of_not_ge before18368).le,before18476⟩
  by_cases before18580 : (n+1)^128 ≤ 2^18580
  · exact RefinedRows.Row18476.certified theta root ⟨(lt_of_not_ge before18476).le,before18580⟩
  by_cases before18684 : (n+1)^128 ≤ 2^18684
  · exact RefinedRows.Row18580.certified theta root ⟨(lt_of_not_ge before18580).le,before18684⟩
  by_cases before18788 : (n+1)^128 ≤ 2^18788
  · exact RefinedRows.Row18684.certified theta root ⟨(lt_of_not_ge before18684).le,before18788⟩
  exact RefinedRows.Row18788.certified theta root ⟨(lt_of_not_ge before18788).le,row.2⟩

#print axioms refined_through_18888

end OppermannP2.HalfJoint
