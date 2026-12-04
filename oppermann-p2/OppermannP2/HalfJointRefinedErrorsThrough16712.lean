import OppermannP2.HalfJointRefinedErrorsThrough16200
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

namespace OppermannP2.HalfJoint

open FirstClamped.Refined (GroupErrorBound)
open HalfGreaves (MarkPrefixBound)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 24000


private theorem row16200 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 16200 16328 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row16200.geometry errors prefixError
    (hi:=16328) (picked:=RefinedRows.Row16200.picked) (price:=RefinedRows.Row16200.price)
    (roughWord:=445185294756) (marks:=426238797412)
    (refined_row_large (by decide : 13000 ≤ 16200) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row16200.rough_checked RefinedRows.Row16200.word_checked RefinedRows.Row16200.checked RefinedRows.Row16200.margin.2

private theorem row16328 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 16328 16456 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row16328.geometry errors prefixError
    (hi:=16456) (picked:=RefinedRows.Row16328.picked) (price:=RefinedRows.Row16328.price)
    (roughWord:=445185300193) (marks:=426447357568)
    (refined_row_large (by decide : 13000 ≤ 16328) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row16328.rough_checked RefinedRows.Row16328.word_checked RefinedRows.Row16328.checked RefinedRows.Row16328.margin.2

private theorem row16456 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 16456 16584 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row16456.geometry errors prefixError
    (hi:=16584) (picked:=RefinedRows.Row16456.picked) (price:=RefinedRows.Row16456.price)
    (roughWord:=445185304604) (marks:=426649841583)
    (refined_row_large (by decide : 13000 ≤ 16456) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row16456.rough_checked RefinedRows.Row16456.word_checked RefinedRows.Row16456.checked RefinedRows.Row16456.margin.2

private theorem row16584 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 16584 16712 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row16584.geometry errors prefixError
    (hi:=16712) (picked:=RefinedRows.Row16584.picked) (price:=RefinedRows.Row16584.price)
    (roughWord:=445185308167) (marks:=426854358770)
    (refined_row_large (by decide : 13000 ≤ 16584) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row16584.rough_checked RefinedRows.Row16584.word_checked RefinedRows.Row16584.checked RefinedRows.Row16584.margin.2

theorem refined_errors_through_16712 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13000 16712 n) : HoldsAt n := by
  by_cases before16200 : (n+1)^128 ≤ 2^16200
  · exact refined_errors_through_16200 errors prefixError ⟨row.1,before16200⟩
  by_cases before16328 : (n+1)^128 ≤ 2^16328
  · exact row16200 errors prefixError ⟨(lt_of_not_ge before16200).le,before16328⟩
  by_cases before16456 : (n+1)^128 ≤ 2^16456
  · exact row16328 errors prefixError ⟨(lt_of_not_ge before16328).le,before16456⟩
  by_cases before16584 : (n+1)^128 ≤ 2^16584
  · exact row16456 errors prefixError ⟨(lt_of_not_ge before16456).le,before16584⟩
  exact row16584 errors prefixError ⟨(lt_of_not_ge before16584).le,row.2⟩

#print axioms refined_errors_through_16712

end OppermannP2.HalfJoint
