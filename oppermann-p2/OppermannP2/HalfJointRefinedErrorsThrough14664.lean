import OppermannP2.HalfJointRefinedErrorsThrough14152
import OppermannP2.HalfJointRefinedRow13640
import OppermannP2.HalfJointRefinedRow13768
import OppermannP2.HalfJointRefinedRow13896
import OppermannP2.HalfJointRefinedRow14024
import OppermannP2.HalfJointRefinedRow14152
import OppermannP2.HalfJointRefinedRow14280
import OppermannP2.HalfJointRefinedRow14408
import OppermannP2.HalfJointRefinedRow14536

namespace OppermannP2.HalfJoint

open FirstClamped.Refined (GroupErrorBound)
open HalfGreaves (MarkPrefixBound)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 24000


private theorem row14152 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 14152 14280 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row14152.geometry errors prefixError
    (hi:=14280) (picked:=RefinedRows.Row14152.picked) (price:=RefinedRows.Row14152.price)
    (roughWord:=445184542536) (marks:=422673211363)
    (refined_row_large (by decide : 13000 ≤ 14152) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row14152.rough_checked RefinedRows.Row14152.word_checked RefinedRows.Row14152.checked RefinedRows.Row14152.margin.2

private theorem row14280 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 14280 14408 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row14280.geometry errors prefixError
    (hi:=14408) (picked:=RefinedRows.Row14280.picked) (price:=RefinedRows.Row14280.price)
    (roughWord:=445184685406) (marks:=422912337764)
    (refined_row_large (by decide : 13000 ≤ 14280) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row14280.rough_checked RefinedRows.Row14280.word_checked RefinedRows.Row14280.checked RefinedRows.Row14280.margin.2

private theorem row14408 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 14408 14536 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row14408.geometry errors prefixError
    (hi:=14536) (picked:=RefinedRows.Row14408.picked) (price:=RefinedRows.Row14408.price)
    (roughWord:=445184802446) (marks:=423144347670)
    (refined_row_large (by decide : 13000 ≤ 14408) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row14408.rough_checked RefinedRows.Row14408.word_checked RefinedRows.Row14408.checked RefinedRows.Row14408.margin.2

private theorem row14536 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 14536 14664 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row14536.geometry errors prefixError
    (hi:=14664) (picked:=RefinedRows.Row14536.picked) (price:=RefinedRows.Row14536.price)
    (roughWord:=445184898272) (marks:=423380052990)
    (refined_row_large (by decide : 13000 ≤ 14536) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row14536.rough_checked RefinedRows.Row14536.word_checked RefinedRows.Row14536.checked RefinedRows.Row14536.margin.2

theorem refined_errors_through_14664 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13000 14664 n) : HoldsAt n := by
  by_cases before14152 : (n+1)^128 ≤ 2^14152
  · exact refined_errors_through_14152 errors prefixError ⟨row.1,before14152⟩
  by_cases before14280 : (n+1)^128 ≤ 2^14280
  · exact row14152 errors prefixError ⟨(lt_of_not_ge before14152).le,before14280⟩
  by_cases before14408 : (n+1)^128 ≤ 2^14408
  · exact row14280 errors prefixError ⟨(lt_of_not_ge before14280).le,before14408⟩
  by_cases before14536 : (n+1)^128 ≤ 2^14536
  · exact row14408 errors prefixError ⟨(lt_of_not_ge before14408).le,before14536⟩
  exact row14536 errors prefixError ⟨(lt_of_not_ge before14536).le,row.2⟩

#print axioms refined_errors_through_14664

end OppermannP2.HalfJoint
