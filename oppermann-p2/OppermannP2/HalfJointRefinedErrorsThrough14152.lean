import OppermannP2.HalfJointRefinedErrorsThrough13640
import OppermannP2.HalfJointRefinedRow13640
import OppermannP2.HalfJointRefinedRow13768
import OppermannP2.HalfJointRefinedRow13896
import OppermannP2.HalfJointRefinedRow14024

namespace OppermannP2.HalfJoint

open FirstClamped.Refined (GroupErrorBound)
open HalfGreaves (MarkPrefixBound)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 24000


private theorem row13640 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13640 13768 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row13640.geometry errors prefixError
    (hi:=13768) (picked:=RefinedRows.Row13640.picked) (price:=RefinedRows.Row13640.price)
    (roughWord:=445183581823) (marks:=421712286471)
    (refined_row_large (by decide : 13000 ≤ 13640) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row13640.rough_checked RefinedRows.Row13640.word_checked RefinedRows.Row13640.checked RefinedRows.Row13640.margin.2

private theorem row13768 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13768 13896 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row13768.geometry errors prefixError
    (hi:=13896) (picked:=RefinedRows.Row13768.picked) (price:=RefinedRows.Row13768.price)
    (roughWord:=445183896901) (marks:=421957588075)
    (refined_row_large (by decide : 13000 ≤ 13768) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row13768.rough_checked RefinedRows.Row13768.word_checked RefinedRows.Row13768.checked RefinedRows.Row13768.margin.2

private theorem row13896 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13896 14024 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row13896.geometry errors prefixError
    (hi:=14024) (picked:=RefinedRows.Row13896.picked) (price:=RefinedRows.Row13896.price)
    (roughWord:=445184155750) (marks:=422195699412)
    (refined_row_large (by decide : 13000 ≤ 13896) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row13896.rough_checked RefinedRows.Row13896.word_checked RefinedRows.Row13896.checked RefinedRows.Row13896.margin.2

private theorem row14024 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 14024 14152 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row14024.geometry errors prefixError
    (hi:=14152) (picked:=RefinedRows.Row14024.picked) (price:=RefinedRows.Row14024.price)
    (roughWord:=445184368234) (marks:=422438040533)
    (refined_row_large (by decide : 13000 ≤ 14024) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row14024.rough_checked RefinedRows.Row14024.word_checked RefinedRows.Row14024.checked RefinedRows.Row14024.margin.2

theorem refined_errors_through_14152 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13000 14152 n) : HoldsAt n := by
  by_cases before13640 : (n+1)^128 ≤ 2^13640
  · exact refined_errors_through_13640 errors prefixError ⟨row.1,before13640⟩
  by_cases before13768 : (n+1)^128 ≤ 2^13768
  · exact row13640 errors prefixError ⟨(lt_of_not_ge before13640).le,before13768⟩
  by_cases before13896 : (n+1)^128 ≤ 2^13896
  · exact row13768 errors prefixError ⟨(lt_of_not_ge before13768).le,before13896⟩
  by_cases before14024 : (n+1)^128 ≤ 2^14024
  · exact row13896 errors prefixError ⟨(lt_of_not_ge before13896).le,before14024⟩
  exact row14024 errors prefixError ⟨(lt_of_not_ge before14024).le,row.2⟩

#print axioms refined_errors_through_14152

end OppermannP2.HalfJoint
