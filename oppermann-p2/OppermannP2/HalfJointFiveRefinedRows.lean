import OppermannP2.HalfJointSecondRefinedVerified
import OppermannP2.HalfJointThirdRefinedVerified
import OppermannP2.HalfJointFourthRefinedVerified
import OppermannP2.HalfJointFifthRefinedVerified

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

theorem five_refined_rows (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 13000 13640 n) : HoldsAt n := by
  by_cases second : (n+1)^128 ≤ 2^13256
  · exact SecondRefined.two_rows theta root ⟨row.1,second⟩
  by_cases third : (n+1)^128 ≤ 2^13384
  · exact ThirdRefined.certified theta root ⟨(lt_of_not_ge second).le,third⟩
  by_cases fourth : (n+1)^128 ≤ 2^13512
  · exact FourthRefined.certified theta root ⟨(lt_of_not_ge third).le,fourth⟩
  exact FifthRefined.certified theta root ⟨(lt_of_not_ge fourth).le,row.2⟩

#print axioms five_refined_rows

end OppermannP2.HalfJoint
