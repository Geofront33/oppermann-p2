import OppermannP2.HalfJointFiveRefinedRows
import OppermannP2.HalfJointRefinedRow13640
import OppermannP2.HalfJointRefinedRow13768
import OppermannP2.HalfJointRefinedRow13896
import OppermannP2.HalfJointRefinedRow14024
import OppermannP2.HalfJointRefinedRow14152
import OppermannP2.HalfJointRefinedRow14280
import OppermannP2.HalfJointRefinedRow14408
import OppermannP2.HalfJointRefinedRow14536
import OppermannP2.HalfJointRefinedRow14664
import OppermannP2.HalfJointRefinedRow14792
import OppermannP2.HalfJointRefinedRow14920
import OppermannP2.HalfJointRefinedRow15048
import OppermannP2.HalfJointRefinedRow15176
import OppermannP2.HalfJointRefinedRow15304
import OppermannP2.HalfJointRefinedRow15432
import OppermannP2.HalfJointRefinedRow15560
import OppermannP2.HalfJointRefinedRow15688
import OppermannP2.HalfJointRefinedRow15816
import OppermannP2.HalfJointRefinedRow15944
import OppermannP2.HalfJointRefinedRow16072
import OppermannP2.HalfJointRefinedRow16200
import OppermannP2.HalfJointRefinedRow16328
import OppermannP2.HalfJointRefinedRow16456
import OppermannP2.HalfJointRefinedRow16584
import OppermannP2.HalfJointRefinedRow16712

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem refined_through_16840 (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 13000 16840 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^13640
  · exact five_refined_rows theta root ⟨row.1,earlier⟩
  by_cases before13768 : (n+1)^128 ≤ 2^13768
  · exact RefinedRows.Row13640.certified theta root ⟨(lt_of_not_ge earlier).le,before13768⟩
  by_cases before13896 : (n+1)^128 ≤ 2^13896
  · exact RefinedRows.Row13768.certified theta root ⟨(lt_of_not_ge before13768).le,before13896⟩
  by_cases before14024 : (n+1)^128 ≤ 2^14024
  · exact RefinedRows.Row13896.certified theta root ⟨(lt_of_not_ge before13896).le,before14024⟩
  by_cases before14152 : (n+1)^128 ≤ 2^14152
  · exact RefinedRows.Row14024.certified theta root ⟨(lt_of_not_ge before14024).le,before14152⟩
  by_cases before14280 : (n+1)^128 ≤ 2^14280
  · exact RefinedRows.Row14152.certified theta root ⟨(lt_of_not_ge before14152).le,before14280⟩
  by_cases before14408 : (n+1)^128 ≤ 2^14408
  · exact RefinedRows.Row14280.certified theta root ⟨(lt_of_not_ge before14280).le,before14408⟩
  by_cases before14536 : (n+1)^128 ≤ 2^14536
  · exact RefinedRows.Row14408.certified theta root ⟨(lt_of_not_ge before14408).le,before14536⟩
  by_cases before14664 : (n+1)^128 ≤ 2^14664
  · exact RefinedRows.Row14536.certified theta root ⟨(lt_of_not_ge before14536).le,before14664⟩
  by_cases before14792 : (n+1)^128 ≤ 2^14792
  · exact RefinedRows.Row14664.certified theta root ⟨(lt_of_not_ge before14664).le,before14792⟩
  by_cases before14920 : (n+1)^128 ≤ 2^14920
  · exact RefinedRows.Row14792.certified theta root ⟨(lt_of_not_ge before14792).le,before14920⟩
  by_cases before15048 : (n+1)^128 ≤ 2^15048
  · exact RefinedRows.Row14920.certified theta root ⟨(lt_of_not_ge before14920).le,before15048⟩
  by_cases before15176 : (n+1)^128 ≤ 2^15176
  · exact RefinedRows.Row15048.certified theta root ⟨(lt_of_not_ge before15048).le,before15176⟩
  by_cases before15304 : (n+1)^128 ≤ 2^15304
  · exact RefinedRows.Row15176.certified theta root ⟨(lt_of_not_ge before15176).le,before15304⟩
  by_cases before15432 : (n+1)^128 ≤ 2^15432
  · exact RefinedRows.Row15304.certified theta root ⟨(lt_of_not_ge before15304).le,before15432⟩
  by_cases before15560 : (n+1)^128 ≤ 2^15560
  · exact RefinedRows.Row15432.certified theta root ⟨(lt_of_not_ge before15432).le,before15560⟩
  by_cases before15688 : (n+1)^128 ≤ 2^15688
  · exact RefinedRows.Row15560.certified theta root ⟨(lt_of_not_ge before15560).le,before15688⟩
  by_cases before15816 : (n+1)^128 ≤ 2^15816
  · exact RefinedRows.Row15688.certified theta root ⟨(lt_of_not_ge before15688).le,before15816⟩
  by_cases before15944 : (n+1)^128 ≤ 2^15944
  · exact RefinedRows.Row15816.certified theta root ⟨(lt_of_not_ge before15816).le,before15944⟩
  by_cases before16072 : (n+1)^128 ≤ 2^16072
  · exact RefinedRows.Row15944.certified theta root ⟨(lt_of_not_ge before15944).le,before16072⟩
  by_cases before16200 : (n+1)^128 ≤ 2^16200
  · exact RefinedRows.Row16072.certified theta root ⟨(lt_of_not_ge before16072).le,before16200⟩
  by_cases before16328 : (n+1)^128 ≤ 2^16328
  · exact RefinedRows.Row16200.certified theta root ⟨(lt_of_not_ge before16200).le,before16328⟩
  by_cases before16456 : (n+1)^128 ≤ 2^16456
  · exact RefinedRows.Row16328.certified theta root ⟨(lt_of_not_ge before16328).le,before16456⟩
  by_cases before16584 : (n+1)^128 ≤ 2^16584
  · exact RefinedRows.Row16456.certified theta root ⟨(lt_of_not_ge before16456).le,before16584⟩
  by_cases before16712 : (n+1)^128 ≤ 2^16712
  · exact RefinedRows.Row16584.certified theta root ⟨(lt_of_not_ge before16584).le,before16712⟩
  exact RefinedRows.Row16712.certified theta root ⟨(lt_of_not_ge before16712).le,row.2⟩

#print axioms refined_through_16840

end OppermannP2.HalfJoint
