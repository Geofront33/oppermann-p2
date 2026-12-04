import OppermannP2.HalfJointRefinedErrorsThrough19268
import OppermannP2.HalfJointRefinedRows18888To19268
import OppermannP2.HalfJointRefinedRows19268To19624

namespace OppermannP2.HalfJoint

open FirstClamped.Refined (GroupErrorBound)
open HalfGreaves (MarkPrefixBound)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 24000


private theorem row19268 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 19268 19360 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row19268.geometry errors prefixError
    (hi:=19360) (picked:=RefinedRows.Row19268.picked) (price:=RefinedRows.Row19268.price)
    (roughWord:=445185322929) (marks:=429416539526)
    (refined_row_large (by decide : 13000 ≤ 19268) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row19268.rough_checked RefinedRows.Row19268.word_checked RefinedRows.Row19268.checked RefinedRows.Row19268.margin.2

private theorem row19360 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 19360 19448 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row19360.geometry errors prefixError
    (hi:=19448) (picked:=RefinedRows.Row19360.picked) (price:=RefinedRows.Row19360.price)
    (roughWord:=445185322953) (marks:=429417673232)
    (refined_row_large (by decide : 13000 ≤ 19360) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row19360.rough_checked RefinedRows.Row19360.word_checked RefinedRows.Row19360.checked RefinedRows.Row19360.margin.2

private theorem row19448 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 19448 19536 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row19448.geometry errors prefixError
    (hi:=19536) (picked:=RefinedRows.Row19448.picked) (price:=RefinedRows.Row19448.price)
    (roughWord:=445185322977) (marks:=429539852420)
    (refined_row_large (by decide : 13000 ≤ 19448) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row19448.rough_checked RefinedRows.Row19448.word_checked RefinedRows.Row19448.checked RefinedRows.Row19448.margin.2

private theorem row19536 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 19536 19624 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row19536.geometry errors prefixError
    (hi:=19624) (picked:=RefinedRows.Row19536.picked) (price:=RefinedRows.Row19536.price)
    (roughWord:=445185322994) (marks:=429658294024)
    (refined_row_large (by decide : 13000 ≤ 19536) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row19536.rough_checked RefinedRows.Row19536.word_checked RefinedRows.Row19536.checked RefinedRows.Row19536.margin.2

theorem refined_errors_through_19624 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13000 19624 n) : HoldsAt n := by
  by_cases before19268 : (n+1)^128 ≤ 2^19268
  · exact refined_errors_through_19268 errors prefixError ⟨row.1,before19268⟩
  by_cases before19360 : (n+1)^128 ≤ 2^19360
  · exact row19268 errors prefixError ⟨(lt_of_not_ge before19268).le,before19360⟩
  by_cases before19448 : (n+1)^128 ≤ 2^19448
  · exact row19360 errors prefixError ⟨(lt_of_not_ge before19360).le,before19448⟩
  by_cases before19536 : (n+1)^128 ≤ 2^19536
  · exact row19448 errors prefixError ⟨(lt_of_not_ge before19448).le,before19536⟩
  exact row19536 errors prefixError ⟨(lt_of_not_ge before19536).le,row.2⟩

#print axioms refined_errors_through_19624

end OppermannP2.HalfJoint
