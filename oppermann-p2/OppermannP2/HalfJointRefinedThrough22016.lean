import OppermannP2.HalfJointRefinedThrough19952
import OppermannP2.HalfJointRefinedRows19952To20256
import OppermannP2.HalfJointRefinedRows20256To20536
import OppermannP2.HalfJointRefinedRows20536To20788
import OppermannP2.HalfJointRefinedRows20788To21020
import OppermannP2.HalfJointRefinedRows21020To21232
import OppermannP2.HalfJointRefinedRows21232To21420
import OppermannP2.HalfJointRefinedRows21420To21592
import OppermannP2.HalfJointRefinedRows21592To21748
import OppermannP2.HalfJointRefinedRows21748To21888
import OppermannP2.HalfJointRefinedRows21888To22016

namespace OppermannP2.HalfJoint

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem refined_through_22016 (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (row : InFiniteScore 13000 22016 n) : HoldsAt n := by
  by_cases earlier : (n+1)^128 ≤ 2^19952
  · exact refined_through_19952 theta root ⟨row.1,earlier⟩
  by_cases before20032 : (n+1)^128 ≤ 2^20032
  · exact RefinedRows.Row19952.certified theta root ⟨(lt_of_not_ge earlier).le,before20032⟩
  by_cases before20108 : (n+1)^128 ≤ 2^20108
  · exact RefinedRows.Row20032.certified theta root ⟨(lt_of_not_ge before20032).le,before20108⟩
  by_cases before20184 : (n+1)^128 ≤ 2^20184
  · exact RefinedRows.Row20108.certified theta root ⟨(lt_of_not_ge before20108).le,before20184⟩
  by_cases before20256 : (n+1)^128 ≤ 2^20256
  · exact RefinedRows.Row20184.certified theta root ⟨(lt_of_not_ge before20184).le,before20256⟩
  by_cases before20328 : (n+1)^128 ≤ 2^20328
  · exact RefinedRows.Row20256.certified theta root ⟨(lt_of_not_ge before20256).le,before20328⟩
  by_cases before20400 : (n+1)^128 ≤ 2^20400
  · exact RefinedRows.Row20328.certified theta root ⟨(lt_of_not_ge before20328).le,before20400⟩
  by_cases before20468 : (n+1)^128 ≤ 2^20468
  · exact RefinedRows.Row20400.certified theta root ⟨(lt_of_not_ge before20400).le,before20468⟩
  by_cases before20536 : (n+1)^128 ≤ 2^20536
  · exact RefinedRows.Row20468.certified theta root ⟨(lt_of_not_ge before20468).le,before20536⟩
  by_cases before20600 : (n+1)^128 ≤ 2^20600
  · exact RefinedRows.Row20536.certified theta root ⟨(lt_of_not_ge before20536).le,before20600⟩
  by_cases before20664 : (n+1)^128 ≤ 2^20664
  · exact RefinedRows.Row20600.certified theta root ⟨(lt_of_not_ge before20600).le,before20664⟩
  by_cases before20728 : (n+1)^128 ≤ 2^20728
  · exact RefinedRows.Row20664.certified theta root ⟨(lt_of_not_ge before20664).le,before20728⟩
  by_cases before20788 : (n+1)^128 ≤ 2^20788
  · exact RefinedRows.Row20728.certified theta root ⟨(lt_of_not_ge before20728).le,before20788⟩
  by_cases before20848 : (n+1)^128 ≤ 2^20848
  · exact RefinedRows.Row20788.certified theta root ⟨(lt_of_not_ge before20788).le,before20848⟩
  by_cases before20908 : (n+1)^128 ≤ 2^20908
  · exact RefinedRows.Row20848.certified theta root ⟨(lt_of_not_ge before20848).le,before20908⟩
  by_cases before20964 : (n+1)^128 ≤ 2^20964
  · exact RefinedRows.Row20908.certified theta root ⟨(lt_of_not_ge before20908).le,before20964⟩
  by_cases before21020 : (n+1)^128 ≤ 2^21020
  · exact RefinedRows.Row20964.certified theta root ⟨(lt_of_not_ge before20964).le,before21020⟩
  by_cases before21076 : (n+1)^128 ≤ 2^21076
  · exact RefinedRows.Row21020.certified theta root ⟨(lt_of_not_ge before21020).le,before21076⟩
  by_cases before21128 : (n+1)^128 ≤ 2^21128
  · exact RefinedRows.Row21076.certified theta root ⟨(lt_of_not_ge before21076).le,before21128⟩
  by_cases before21180 : (n+1)^128 ≤ 2^21180
  · exact RefinedRows.Row21128.certified theta root ⟨(lt_of_not_ge before21128).le,before21180⟩
  by_cases before21232 : (n+1)^128 ≤ 2^21232
  · exact RefinedRows.Row21180.certified theta root ⟨(lt_of_not_ge before21180).le,before21232⟩
  by_cases before21280 : (n+1)^128 ≤ 2^21280
  · exact RefinedRows.Row21232.certified theta root ⟨(lt_of_not_ge before21232).le,before21280⟩
  by_cases before21328 : (n+1)^128 ≤ 2^21328
  · exact RefinedRows.Row21280.certified theta root ⟨(lt_of_not_ge before21280).le,before21328⟩
  by_cases before21376 : (n+1)^128 ≤ 2^21376
  · exact RefinedRows.Row21328.certified theta root ⟨(lt_of_not_ge before21328).le,before21376⟩
  by_cases before21420 : (n+1)^128 ≤ 2^21420
  · exact RefinedRows.Row21376.certified theta root ⟨(lt_of_not_ge before21376).le,before21420⟩
  by_cases before21464 : (n+1)^128 ≤ 2^21464
  · exact RefinedRows.Row21420.certified theta root ⟨(lt_of_not_ge before21420).le,before21464⟩
  by_cases before21508 : (n+1)^128 ≤ 2^21508
  · exact RefinedRows.Row21464.certified theta root ⟨(lt_of_not_ge before21464).le,before21508⟩
  by_cases before21552 : (n+1)^128 ≤ 2^21552
  · exact RefinedRows.Row21508.certified theta root ⟨(lt_of_not_ge before21508).le,before21552⟩
  by_cases before21592 : (n+1)^128 ≤ 2^21592
  · exact RefinedRows.Row21552.certified theta root ⟨(lt_of_not_ge before21552).le,before21592⟩
  by_cases before21632 : (n+1)^128 ≤ 2^21632
  · exact RefinedRows.Row21592.certified theta root ⟨(lt_of_not_ge before21592).le,before21632⟩
  by_cases before21672 : (n+1)^128 ≤ 2^21672
  · exact RefinedRows.Row21632.certified theta root ⟨(lt_of_not_ge before21632).le,before21672⟩
  by_cases before21712 : (n+1)^128 ≤ 2^21712
  · exact RefinedRows.Row21672.certified theta root ⟨(lt_of_not_ge before21672).le,before21712⟩
  by_cases before21748 : (n+1)^128 ≤ 2^21748
  · exact RefinedRows.Row21712.certified theta root ⟨(lt_of_not_ge before21712).le,before21748⟩
  by_cases before21784 : (n+1)^128 ≤ 2^21784
  · exact RefinedRows.Row21748.certified theta root ⟨(lt_of_not_ge before21748).le,before21784⟩
  by_cases before21820 : (n+1)^128 ≤ 2^21820
  · exact RefinedRows.Row21784.certified theta root ⟨(lt_of_not_ge before21784).le,before21820⟩
  by_cases before21856 : (n+1)^128 ≤ 2^21856
  · exact RefinedRows.Row21820.certified theta root ⟨(lt_of_not_ge before21820).le,before21856⟩
  by_cases before21888 : (n+1)^128 ≤ 2^21888
  · exact RefinedRows.Row21856.certified theta root ⟨(lt_of_not_ge before21856).le,before21888⟩
  by_cases before21920 : (n+1)^128 ≤ 2^21920
  · exact RefinedRows.Row21888.certified theta root ⟨(lt_of_not_ge before21888).le,before21920⟩
  by_cases before21952 : (n+1)^128 ≤ 2^21952
  · exact RefinedRows.Row21920.certified theta root ⟨(lt_of_not_ge before21920).le,before21952⟩
  by_cases before21984 : (n+1)^128 ≤ 2^21984
  · exact RefinedRows.Row21952.certified theta root ⟨(lt_of_not_ge before21952).le,before21984⟩
  exact RefinedRows.Row21984.certified theta root ⟨(lt_of_not_ge before21984).le,row.2⟩

#print axioms refined_through_22016

end OppermannP2.HalfJoint
