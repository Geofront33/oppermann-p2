import OppermannP2.HalfJointRefinedErrorsThrough22376
import OppermannP2.HalfJointRefinedRows22376To22456
import OppermannP2.HalfJointRefinedRows22456To22520
import OppermannP2.HalfJointRefinedRows22520To22584
import OppermannP2.HalfJointRefinedRows22584To22636

namespace OppermannP2.HalfJoint

open FirstClamped.Refined (GroupErrorBound)
open HalfGreaves (MarkPrefixBound)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 24000


private theorem row22376 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22376 22396 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22376.geometry errors prefixError
    (hi:=22396) (picked:=RefinedRows.Row22376.picked) (price:=RefinedRows.Row22376.price)
    (roughWord:=445185323076) (marks:=431578951644)
    (refined_row_large (by decide : 13000 ≤ 22376) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22376.rough_checked RefinedRows.Row22376.word_checked RefinedRows.Row22376.checked RefinedRows.Row22376.margin.2

private theorem row22396 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22396 22416 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22396.geometry errors prefixError
    (hi:=22416) (picked:=RefinedRows.Row22396.picked) (price:=RefinedRows.Row22396.price)
    (roughWord:=445185323076) (marks:=431602593144)
    (refined_row_large (by decide : 13000 ≤ 22396) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22396.rough_checked RefinedRows.Row22396.word_checked RefinedRows.Row22396.checked RefinedRows.Row22396.margin.2

private theorem row22416 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22416 22436 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22416.geometry errors prefixError
    (hi:=22436) (picked:=RefinedRows.Row22416.picked) (price:=RefinedRows.Row22416.price)
    (roughWord:=445185323076) (marks:=431626332139)
    (refined_row_large (by decide : 13000 ≤ 22416) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22416.rough_checked RefinedRows.Row22416.word_checked RefinedRows.Row22416.checked RefinedRows.Row22416.margin.2

private theorem row22436 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22436 22456 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22436.geometry errors prefixError
    (hi:=22456) (picked:=RefinedRows.Row22436.picked) (price:=RefinedRows.Row22436.price)
    (roughWord:=445185323076) (marks:=431650170656)
    (refined_row_large (by decide : 13000 ≤ 22436) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22436.rough_checked RefinedRows.Row22436.word_checked RefinedRows.Row22436.checked RefinedRows.Row22436.margin.2

private theorem row22456 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22456 22472 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22456.geometry errors prefixError
    (hi:=22472) (picked:=RefinedRows.Row22456.picked) (price:=RefinedRows.Row22456.price)
    (roughWord:=445185323076) (marks:=431589941173)
    (refined_row_large (by decide : 13000 ≤ 22456) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22456.rough_checked RefinedRows.Row22456.word_checked RefinedRows.Row22456.checked RefinedRows.Row22456.margin.2

private theorem row22472 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22472 22488 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22472.geometry errors prefixError
    (hi:=22488) (picked:=RefinedRows.Row22472.picked) (price:=RefinedRows.Row22472.price)
    (roughWord:=445185323076) (marks:=431609027843)
    (refined_row_large (by decide : 13000 ≤ 22472) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22472.rough_checked RefinedRows.Row22472.word_checked RefinedRows.Row22472.checked RefinedRows.Row22472.margin.2

private theorem row22488 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22488 22504 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22488.geometry errors prefixError
    (hi:=22504) (picked:=RefinedRows.Row22488.picked) (price:=RefinedRows.Row22488.price)
    (roughWord:=445185323076) (marks:=431628008929)
    (refined_row_large (by decide : 13000 ≤ 22488) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22488.rough_checked RefinedRows.Row22488.word_checked RefinedRows.Row22488.checked RefinedRows.Row22488.margin.2

private theorem row22504 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22504 22520 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22504.geometry errors prefixError
    (hi:=22520) (picked:=RefinedRows.Row22504.picked) (price:=RefinedRows.Row22504.price)
    (roughWord:=445185323077) (marks:=431646884656)
    (refined_row_large (by decide : 13000 ≤ 22504) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22504.rough_checked RefinedRows.Row22504.word_checked RefinedRows.Row22504.checked RefinedRows.Row22504.margin.2

private theorem row22520 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22520 22536 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22520.geometry errors prefixError
    (hi:=22536) (picked:=RefinedRows.Row22520.picked) (price:=RefinedRows.Row22520.price)
    (roughWord:=445185323077) (marks:=431665651713)
    (refined_row_large (by decide : 13000 ≤ 22520) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22520.rough_checked RefinedRows.Row22520.word_checked RefinedRows.Row22520.checked RefinedRows.Row22520.margin.2

private theorem row22536 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22536 22552 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22536.geometry errors prefixError
    (hi:=22552) (picked:=RefinedRows.Row22536.picked) (price:=RefinedRows.Row22536.price)
    (roughWord:=445185323077) (marks:=431684312553)
    (refined_row_large (by decide : 13000 ≤ 22536) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22536.rough_checked RefinedRows.Row22536.word_checked RefinedRows.Row22536.checked RefinedRows.Row22536.margin.2

private theorem row22552 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22552 22568 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22552.geometry errors prefixError
    (hi:=22568) (picked:=RefinedRows.Row22552.picked) (price:=RefinedRows.Row22552.price)
    (roughWord:=445185323077) (marks:=431702868920)
    (refined_row_large (by decide : 13000 ≤ 22552) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22552.rough_checked RefinedRows.Row22552.word_checked RefinedRows.Row22552.checked RefinedRows.Row22552.margin.2

private theorem row22568 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22568 22584 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22568.geometry errors prefixError
    (hi:=22584) (picked:=RefinedRows.Row22568.picked) (price:=RefinedRows.Row22568.price)
    (roughWord:=445185323077) (marks:=431721321077)
    (refined_row_large (by decide : 13000 ≤ 22568) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22568.rough_checked RefinedRows.Row22568.word_checked RefinedRows.Row22568.checked RefinedRows.Row22568.margin.2

private theorem row22584 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22584 22600 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22584.geometry errors prefixError
    (hi:=22600) (picked:=RefinedRows.Row22584.picked) (price:=RefinedRows.Row22584.price)
    (roughWord:=445185323077) (marks:=431739691347)
    (refined_row_large (by decide : 13000 ≤ 22584) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22584.rough_checked RefinedRows.Row22584.word_checked RefinedRows.Row22584.checked RefinedRows.Row22584.margin.2

private theorem row22600 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22600 22612 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22600.geometry errors prefixError
    (hi:=22612) (picked:=RefinedRows.Row22600.picked) (price:=RefinedRows.Row22600.price)
    (roughWord:=445185323077) (marks:=431675371141)
    (refined_row_large (by decide : 13000 ≤ 22600) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22600.rough_checked RefinedRows.Row22600.word_checked RefinedRows.Row22600.checked RefinedRows.Row22600.margin.2

private theorem row22612 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22612 22624 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22612.geometry errors prefixError
    (hi:=22624) (picked:=RefinedRows.Row22612.picked) (price:=RefinedRows.Row22612.price)
    (roughWord:=445185323077) (marks:=431689297597)
    (refined_row_large (by decide : 13000 ≤ 22612) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22612.rough_checked RefinedRows.Row22612.word_checked RefinedRows.Row22612.checked RefinedRows.Row22612.margin.2

private theorem row22624 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22624 22636 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22624.geometry errors prefixError
    (hi:=22636) (picked:=RefinedRows.Row22624.picked) (price:=RefinedRows.Row22624.price)
    (roughWord:=445185323077) (marks:=431703258910)
    (refined_row_large (by decide : 13000 ≤ 22624) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22624.rough_checked RefinedRows.Row22624.word_checked RefinedRows.Row22624.checked RefinedRows.Row22624.margin.2

theorem refined_errors_through_22636 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13000 22636 n) : HoldsAt n := by
  by_cases before22376 : (n+1)^128 ≤ 2^22376
  · exact refined_errors_through_22376 errors prefixError ⟨row.1,before22376⟩
  by_cases before22396 : (n+1)^128 ≤ 2^22396
  · exact row22376 errors prefixError ⟨(lt_of_not_ge before22376).le,before22396⟩
  by_cases before22416 : (n+1)^128 ≤ 2^22416
  · exact row22396 errors prefixError ⟨(lt_of_not_ge before22396).le,before22416⟩
  by_cases before22436 : (n+1)^128 ≤ 2^22436
  · exact row22416 errors prefixError ⟨(lt_of_not_ge before22416).le,before22436⟩
  by_cases before22456 : (n+1)^128 ≤ 2^22456
  · exact row22436 errors prefixError ⟨(lt_of_not_ge before22436).le,before22456⟩
  by_cases before22472 : (n+1)^128 ≤ 2^22472
  · exact row22456 errors prefixError ⟨(lt_of_not_ge before22456).le,before22472⟩
  by_cases before22488 : (n+1)^128 ≤ 2^22488
  · exact row22472 errors prefixError ⟨(lt_of_not_ge before22472).le,before22488⟩
  by_cases before22504 : (n+1)^128 ≤ 2^22504
  · exact row22488 errors prefixError ⟨(lt_of_not_ge before22488).le,before22504⟩
  by_cases before22520 : (n+1)^128 ≤ 2^22520
  · exact row22504 errors prefixError ⟨(lt_of_not_ge before22504).le,before22520⟩
  by_cases before22536 : (n+1)^128 ≤ 2^22536
  · exact row22520 errors prefixError ⟨(lt_of_not_ge before22520).le,before22536⟩
  by_cases before22552 : (n+1)^128 ≤ 2^22552
  · exact row22536 errors prefixError ⟨(lt_of_not_ge before22536).le,before22552⟩
  by_cases before22568 : (n+1)^128 ≤ 2^22568
  · exact row22552 errors prefixError ⟨(lt_of_not_ge before22552).le,before22568⟩
  by_cases before22584 : (n+1)^128 ≤ 2^22584
  · exact row22568 errors prefixError ⟨(lt_of_not_ge before22568).le,before22584⟩
  by_cases before22600 : (n+1)^128 ≤ 2^22600
  · exact row22584 errors prefixError ⟨(lt_of_not_ge before22584).le,before22600⟩
  by_cases before22612 : (n+1)^128 ≤ 2^22612
  · exact row22600 errors prefixError ⟨(lt_of_not_ge before22600).le,before22612⟩
  by_cases before22624 : (n+1)^128 ≤ 2^22624
  · exact row22612 errors prefixError ⟨(lt_of_not_ge before22612).le,before22624⟩
  exact row22624 errors prefixError ⟨(lt_of_not_ge before22624).le,row.2⟩

#print axioms refined_errors_through_22636

end OppermannP2.HalfJoint
