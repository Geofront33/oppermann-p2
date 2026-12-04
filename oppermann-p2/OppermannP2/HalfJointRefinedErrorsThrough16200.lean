import OppermannP2.HalfJointRefinedErrorsThrough15688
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

namespace OppermannP2.HalfJoint

open FirstClamped.Refined (GroupErrorBound)
open HalfGreaves (MarkPrefixBound)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 24000


private theorem row15688 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 15688 15816 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row15688.geometry errors prefixError
    (hi:=15816) (picked:=RefinedRows.Row15688.picked) (price:=RefinedRows.Row15688.price)
    (roughWord:=445185257036) (marks:=425392982054)
    (refined_row_large (by decide : 13000 ≤ 15688) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row15688.rough_checked RefinedRows.Row15688.word_checked RefinedRows.Row15688.checked RefinedRows.Row15688.margin.2

private theorem row15816 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 15816 15944 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row15816.geometry errors prefixError
    (hi:=15944) (picked:=RefinedRows.Row15816.picked) (price:=RefinedRows.Row15816.price)
    (roughWord:=445185269576) (marks:=425609602233)
    (refined_row_large (by decide : 13000 ≤ 15816) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row15816.rough_checked RefinedRows.Row15816.word_checked RefinedRows.Row15816.checked RefinedRows.Row15816.margin.2

private theorem row15944 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 15944 16072 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row15944.geometry errors prefixError
    (hi:=16072) (picked:=RefinedRows.Row15944.picked) (price:=RefinedRows.Row15944.price)
    (roughWord:=445185279767) (marks:=425819831974)
    (refined_row_large (by decide : 13000 ≤ 15944) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row15944.rough_checked RefinedRows.Row15944.word_checked RefinedRows.Row15944.checked RefinedRows.Row15944.margin.2

private theorem row16072 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 16072 16200 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row16072.geometry errors prefixError
    (hi:=16200) (picked:=RefinedRows.Row16072.picked) (price:=RefinedRows.Row16072.price)
    (roughWord:=445185288036) (marks:=426032431622)
    (refined_row_large (by decide : 13000 ≤ 16072) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row16072.rough_checked RefinedRows.Row16072.word_checked RefinedRows.Row16072.checked RefinedRows.Row16072.margin.2

theorem refined_errors_through_16200 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13000 16200 n) : HoldsAt n := by
  by_cases before15688 : (n+1)^128 ≤ 2^15688
  · exact refined_errors_through_15688 errors prefixError ⟨row.1,before15688⟩
  by_cases before15816 : (n+1)^128 ≤ 2^15816
  · exact row15688 errors prefixError ⟨(lt_of_not_ge before15688).le,before15816⟩
  by_cases before15944 : (n+1)^128 ≤ 2^15944
  · exact row15816 errors prefixError ⟨(lt_of_not_ge before15816).le,before15944⟩
  by_cases before16072 : (n+1)^128 ≤ 2^16072
  · exact row15944 errors prefixError ⟨(lt_of_not_ge before15944).le,before16072⟩
  exact row16072 errors prefixError ⟨(lt_of_not_ge before16072).le,row.2⟩

#print axioms refined_errors_through_16200

end OppermannP2.HalfJoint
