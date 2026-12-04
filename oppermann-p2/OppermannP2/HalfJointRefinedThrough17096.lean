import OppermannP2.HalfJointRefinedThrough16840
import OppermannP2.HalfJointRefinedRows16840To17096

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem refined_through_17096 (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 13000 17096 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^16840
  · exact refined_through_16840 theta root ⟨row.1,earlier⟩
  by_cases before16904 : (n+1)^128 ≤ 2^16904
  · exact RefinedRows.Row16840.certified theta root ⟨(lt_of_not_ge earlier).le,before16904⟩
  by_cases before16968 : (n+1)^128 ≤ 2^16968
  · exact RefinedRows.Row16904.certified theta root ⟨(lt_of_not_ge before16904).le,before16968⟩
  by_cases before17032 : (n+1)^128 ≤ 2^17032
  · exact RefinedRows.Row16968.certified theta root ⟨(lt_of_not_ge before16968).le,before17032⟩
  exact RefinedRows.Row17032.certified theta root ⟨(lt_of_not_ge before17032).le,row.2⟩

#print axioms refined_through_17096

end OppermannP2.HalfJoint
