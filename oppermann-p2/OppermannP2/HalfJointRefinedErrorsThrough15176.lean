import OppermannP2.HalfJointRefinedErrorsThrough14664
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

namespace OppermannP2.HalfJoint

open FirstClamped.Refined (GroupErrorBound)
open HalfGreaves (MarkPrefixBound)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 24000


private theorem row14664 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 14664 14792 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row14664.geometry errors prefixError
    (hi:=14792) (picked:=RefinedRows.Row14664.picked) (price:=RefinedRows.Row14664.price)
    (roughWord:=445184976679) (marks:=423608722735)
    (refined_row_large (by decide : 13000 ≤ 14664) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row14664.rough_checked RefinedRows.Row14664.word_checked RefinedRows.Row14664.checked RefinedRows.Row14664.margin.2

private theorem row14792 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 14792 14920 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row14792.geometry errors prefixError
    (hi:=14920) (picked:=RefinedRows.Row14792.picked) (price:=RefinedRows.Row14792.price)
    (roughWord:=445185040793) (marks:=423840832211)
    (refined_row_large (by decide : 13000 ≤ 14792) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row14792.rough_checked RefinedRows.Row14792.word_checked RefinedRows.Row14792.checked RefinedRows.Row14792.margin.2

private theorem row14920 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 14920 15048 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row14920.geometry errors prefixError
    (hi:=15048) (picked:=RefinedRows.Row14920.picked) (price:=RefinedRows.Row14920.price)
    (roughWord:=445185093196) (marks:=424066006751)
    (refined_row_large (by decide : 13000 ≤ 14920) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row14920.rough_checked RefinedRows.Row14920.word_checked RefinedRows.Row14920.checked RefinedRows.Row14920.margin.2

private theorem row15048 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 15048 15176 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row15048.geometry errors prefixError
    (hi:=15176) (picked:=RefinedRows.Row15048.picked) (price:=RefinedRows.Row15048.price)
    (roughWord:=445185136002) (marks:=424294380829)
    (refined_row_large (by decide : 13000 ≤ 15048) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row15048.rough_checked RefinedRows.Row15048.word_checked RefinedRows.Row15048.checked RefinedRows.Row15048.margin.2

theorem refined_errors_through_15176 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13000 15176 n) : HoldsAt n := by
  by_cases before14664 : (n+1)^128 ≤ 2^14664
  · exact refined_errors_through_14664 errors prefixError ⟨row.1,before14664⟩
  by_cases before14792 : (n+1)^128 ≤ 2^14792
  · exact row14664 errors prefixError ⟨(lt_of_not_ge before14664).le,before14792⟩
  by_cases before14920 : (n+1)^128 ≤ 2^14920
  · exact row14792 errors prefixError ⟨(lt_of_not_ge before14792).le,before14920⟩
  by_cases before15048 : (n+1)^128 ≤ 2^15048
  · exact row14920 errors prefixError ⟨(lt_of_not_ge before14920).le,before15048⟩
  exact row15048 errors prefixError ⟨(lt_of_not_ge before15048).le,row.2⟩

#print axioms refined_errors_through_15176

end OppermannP2.HalfJoint
