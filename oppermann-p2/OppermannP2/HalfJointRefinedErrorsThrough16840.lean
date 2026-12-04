import OppermannP2.HalfJointRefinedErrorsThrough16712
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

open FirstClamped.Refined (GroupErrorBound)
open HalfGreaves (MarkPrefixBound)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 24000


private theorem row16712 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 16712 16840 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row16712.geometry errors prefixError
    (hi:=16840) (picked:=RefinedRows.Row16712.picked) (price:=RefinedRows.Row16712.price)
    (roughWord:=445185311060) (marks:=427052962185)
    (refined_row_large (by decide : 13000 ≤ 16712) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row16712.rough_checked RefinedRows.Row16712.word_checked RefinedRows.Row16712.checked RefinedRows.Row16712.margin.2

theorem refined_errors_through_16840 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13000 16840 n) : HoldsAt n := by
  by_cases before16712 : (n+1)^128 ≤ 2^16712
  · exact refined_errors_through_16712 errors prefixError ⟨row.1,before16712⟩
  exact row16712 errors prefixError ⟨(lt_of_not_ge before16712).le,row.2⟩

#print axioms refined_errors_through_16840

end OppermannP2.HalfJoint
