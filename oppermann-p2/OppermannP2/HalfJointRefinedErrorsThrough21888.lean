import OppermannP2.HalfJointRefinedErrorsThrough21420
import OppermannP2.HalfJointRefinedRows19952To20256
import OppermannP2.HalfJointRefinedRows20256To20536
import OppermannP2.HalfJointRefinedRows20536To20788
import OppermannP2.HalfJointRefinedRows20788To21020
import OppermannP2.HalfJointRefinedRows21020To21232
import OppermannP2.HalfJointRefinedRows21232To21420
import OppermannP2.HalfJointRefinedRows21420To21592
import OppermannP2.HalfJointRefinedRows21592To21748
import OppermannP2.HalfJointRefinedRows21748To21888

namespace OppermannP2.HalfJoint

open FirstClamped.Refined (GroupErrorBound)
open HalfGreaves (MarkPrefixBound)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 24000


private theorem row21420 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 21420 21464 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row21420.geometry errors prefixError
    (hi:=21464) (picked:=RefinedRows.Row21420.picked) (price:=RefinedRows.Row21420.price)
    (roughWord:=445185323075) (marks:=430957163451)
    (refined_row_large (by decide : 13000 ≤ 21420) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row21420.rough_checked RefinedRows.Row21420.word_checked RefinedRows.Row21420.checked RefinedRows.Row21420.margin.2

private theorem row21464 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 21464 21508 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row21464.geometry errors prefixError
    (hi:=21508) (picked:=RefinedRows.Row21464.picked) (price:=RefinedRows.Row21464.price)
    (roughWord:=445185323075) (marks:=431012265125)
    (refined_row_large (by decide : 13000 ≤ 21464) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row21464.rough_checked RefinedRows.Row21464.word_checked RefinedRows.Row21464.checked RefinedRows.Row21464.margin.2

private theorem row21508 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 21508 21552 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row21508.geometry errors prefixError
    (hi:=21552) (picked:=RefinedRows.Row21508.picked) (price:=RefinedRows.Row21508.price)
    (roughWord:=445185323075) (marks:=431066469479)
    (refined_row_large (by decide : 13000 ≤ 21508) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row21508.rough_checked RefinedRows.Row21508.word_checked RefinedRows.Row21508.checked RefinedRows.Row21508.margin.2

private theorem row21552 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 21552 21592 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row21552.geometry errors prefixError
    (hi:=21592) (picked:=RefinedRows.Row21552.picked) (price:=RefinedRows.Row21552.price)
    (roughWord:=445185323075) (marks:=431027246886)
    (refined_row_large (by decide : 13000 ≤ 21552) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row21552.rough_checked RefinedRows.Row21552.word_checked RefinedRows.Row21552.checked RefinedRows.Row21552.margin.2

private theorem row21592 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 21592 21632 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row21592.geometry errors prefixError
    (hi:=21632) (picked:=RefinedRows.Row21592.picked) (price:=RefinedRows.Row21592.price)
    (roughWord:=445185323075) (marks:=431075894578)
    (refined_row_large (by decide : 13000 ≤ 21592) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row21592.rough_checked RefinedRows.Row21592.word_checked RefinedRows.Row21592.checked RefinedRows.Row21592.margin.2

private theorem row21632 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 21632 21672 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row21632.geometry errors prefixError
    (hi:=21672) (picked:=RefinedRows.Row21632.picked) (price:=RefinedRows.Row21632.price)
    (roughWord:=445185323075) (marks:=431124958903)
    (refined_row_large (by decide : 13000 ≤ 21632) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row21632.rough_checked RefinedRows.Row21632.word_checked RefinedRows.Row21632.checked RefinedRows.Row21632.margin.2

private theorem row21672 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 21672 21712 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row21672.geometry errors prefixError
    (hi:=21712) (picked:=RefinedRows.Row21672.picked) (price:=RefinedRows.Row21672.price)
    (roughWord:=445185323075) (marks:=431174441073)
    (refined_row_large (by decide : 13000 ≤ 21672) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row21672.rough_checked RefinedRows.Row21672.word_checked RefinedRows.Row21672.checked RefinedRows.Row21672.margin.2

private theorem row21712 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 21712 21748 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row21712.geometry errors prefixError
    (hi:=21748) (picked:=RefinedRows.Row21712.picked) (price:=RefinedRows.Row21712.price)
    (roughWord:=445185323075) (marks:=431132849858)
    (refined_row_large (by decide : 13000 ≤ 21712) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row21712.rough_checked RefinedRows.Row21712.word_checked RefinedRows.Row21712.checked RefinedRows.Row21712.margin.2

private theorem row21748 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 21748 21784 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row21748.geometry errors prefixError
    (hi:=21784) (picked:=RefinedRows.Row21748.picked) (price:=RefinedRows.Row21748.price)
    (roughWord:=445185323076) (marks:=431176937799)
    (refined_row_large (by decide : 13000 ≤ 21748) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row21748.rough_checked RefinedRows.Row21748.word_checked RefinedRows.Row21748.checked RefinedRows.Row21748.margin.2

private theorem row21784 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 21784 21820 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row21784.geometry errors prefixError
    (hi:=21820) (picked:=RefinedRows.Row21784.picked) (price:=RefinedRows.Row21784.price)
    (roughWord:=445185323076) (marks:=431220440754)
    (refined_row_large (by decide : 13000 ≤ 21784) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row21784.rough_checked RefinedRows.Row21784.word_checked RefinedRows.Row21784.checked RefinedRows.Row21784.margin.2

private theorem row21820 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 21820 21856 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row21820.geometry errors prefixError
    (hi:=21856) (picked:=RefinedRows.Row21820.picked) (price:=RefinedRows.Row21820.price)
    (roughWord:=445185323076) (marks:=431263437980)
    (refined_row_large (by decide : 13000 ≤ 21820) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row21820.rough_checked RefinedRows.Row21820.word_checked RefinedRows.Row21820.checked RefinedRows.Row21820.margin.2

private theorem row21856 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 21856 21888 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row21856.geometry errors prefixError
    (hi:=21888) (picked:=RefinedRows.Row21856.picked) (price:=RefinedRows.Row21856.price)
    (roughWord:=445185323076) (marks:=431217041478)
    (refined_row_large (by decide : 13000 ≤ 21856) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row21856.rough_checked RefinedRows.Row21856.word_checked RefinedRows.Row21856.checked RefinedRows.Row21856.margin.2

theorem refined_errors_through_21888 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13000 21888 n) : HoldsAt n := by
  by_cases before21420 : (n+1)^128 ≤ 2^21420
  · exact refined_errors_through_21420 errors prefixError ⟨row.1,before21420⟩
  by_cases before21464 : (n+1)^128 ≤ 2^21464
  · exact row21420 errors prefixError ⟨(lt_of_not_ge before21420).le,before21464⟩
  by_cases before21508 : (n+1)^128 ≤ 2^21508
  · exact row21464 errors prefixError ⟨(lt_of_not_ge before21464).le,before21508⟩
  by_cases before21552 : (n+1)^128 ≤ 2^21552
  · exact row21508 errors prefixError ⟨(lt_of_not_ge before21508).le,before21552⟩
  by_cases before21592 : (n+1)^128 ≤ 2^21592
  · exact row21552 errors prefixError ⟨(lt_of_not_ge before21552).le,before21592⟩
  by_cases before21632 : (n+1)^128 ≤ 2^21632
  · exact row21592 errors prefixError ⟨(lt_of_not_ge before21592).le,before21632⟩
  by_cases before21672 : (n+1)^128 ≤ 2^21672
  · exact row21632 errors prefixError ⟨(lt_of_not_ge before21632).le,before21672⟩
  by_cases before21712 : (n+1)^128 ≤ 2^21712
  · exact row21672 errors prefixError ⟨(lt_of_not_ge before21672).le,before21712⟩
  by_cases before21748 : (n+1)^128 ≤ 2^21748
  · exact row21712 errors prefixError ⟨(lt_of_not_ge before21712).le,before21748⟩
  by_cases before21784 : (n+1)^128 ≤ 2^21784
  · exact row21748 errors prefixError ⟨(lt_of_not_ge before21748).le,before21784⟩
  by_cases before21820 : (n+1)^128 ≤ 2^21820
  · exact row21784 errors prefixError ⟨(lt_of_not_ge before21784).le,before21820⟩
  by_cases before21856 : (n+1)^128 ≤ 2^21856
  · exact row21820 errors prefixError ⟨(lt_of_not_ge before21820).le,before21856⟩
  exact row21856 errors prefixError ⟨(lt_of_not_ge before21856).le,row.2⟩

#print axioms refined_errors_through_21888

end OppermannP2.HalfJoint
