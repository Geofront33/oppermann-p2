import OppermannP2.HalfJointRefinedErrorsThrough20788
import OppermannP2.HalfJointRefinedRows19952To20256
import OppermannP2.HalfJointRefinedRows20256To20536
import OppermannP2.HalfJointRefinedRows20536To20788
import OppermannP2.HalfJointRefinedRows20788To21020
import OppermannP2.HalfJointRefinedRows21020To21232
import OppermannP2.HalfJointRefinedRows21232To21420

namespace OppermannP2.HalfJoint

open FirstClamped.Refined (GroupErrorBound)
open HalfGreaves (MarkPrefixBound)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 24000


private theorem row20788 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 20788 20848 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row20788.geometry errors prefixError
    (hi:=20848) (picked:=RefinedRows.Row20788.picked) (price:=RefinedRows.Row20788.price)
    (roughWord:=445185323069) (marks:=430548520252)
    (refined_row_large (by decide : 13000 ≤ 20788) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row20788.rough_checked RefinedRows.Row20788.word_checked RefinedRows.Row20788.checked RefinedRows.Row20788.margin.2

private theorem row20848 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 20848 20908 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row20848.geometry errors prefixError
    (hi:=20908) (picked:=RefinedRows.Row20848.picked) (price:=RefinedRows.Row20848.price)
    (roughWord:=445185323070) (marks:=430624427849)
    (refined_row_large (by decide : 13000 ≤ 20848) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row20848.rough_checked RefinedRows.Row20848.word_checked RefinedRows.Row20848.checked RefinedRows.Row20848.margin.2

private theorem row20908 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 20908 20964 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row20908.geometry errors prefixError
    (hi:=20964) (picked:=RefinedRows.Row20908.picked) (price:=RefinedRows.Row20908.price)
    (roughWord:=445185323071) (marks:=430602528111)
    (refined_row_large (by decide : 13000 ≤ 20908) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row20908.rough_checked RefinedRows.Row20908.word_checked RefinedRows.Row20908.checked RefinedRows.Row20908.margin.2

private theorem row20964 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 20964 21020 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row20964.geometry errors prefixError
    (hi:=21020) (picked:=RefinedRows.Row20964.picked) (price:=RefinedRows.Row20964.price)
    (roughWord:=445185323071) (marks:=430674385090)
    (refined_row_large (by decide : 13000 ≤ 20964) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row20964.rough_checked RefinedRows.Row20964.word_checked RefinedRows.Row20964.checked RefinedRows.Row20964.margin.2

private theorem row21020 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 21020 21076 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row21020.geometry errors prefixError
    (hi:=21076) (picked:=RefinedRows.Row21020.picked) (price:=RefinedRows.Row21020.price)
    (roughWord:=445185323073) (marks:=430744705167)
    (refined_row_large (by decide : 13000 ≤ 21020) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row21020.rough_checked RefinedRows.Row21020.word_checked RefinedRows.Row21020.checked RefinedRows.Row21020.margin.2

private theorem row21076 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 21076 21128 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row21076.geometry errors prefixError
    (hi:=21128) (picked:=RefinedRows.Row21076.picked) (price:=RefinedRows.Row21076.price)
    (roughWord:=445185323074) (marks:=430716804242)
    (refined_row_large (by decide : 13000 ≤ 21076) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row21076.rough_checked RefinedRows.Row21076.word_checked RefinedRows.Row21076.checked RefinedRows.Row21076.margin.2

private theorem row21128 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 21128 21180 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row21128.geometry errors prefixError
    (hi:=21180) (picked:=RefinedRows.Row21128.picked) (price:=RefinedRows.Row21128.price)
    (roughWord:=445185323074) (marks:=430782341934)
    (refined_row_large (by decide : 13000 ≤ 21128) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row21128.rough_checked RefinedRows.Row21128.word_checked RefinedRows.Row21128.checked RefinedRows.Row21128.margin.2

private theorem row21180 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 21180 21232 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row21180.geometry errors prefixError
    (hi:=21232) (picked:=RefinedRows.Row21180.picked) (price:=RefinedRows.Row21180.price)
    (roughWord:=445185323074) (marks:=430848501917)
    (refined_row_large (by decide : 13000 ≤ 21180) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row21180.rough_checked RefinedRows.Row21180.word_checked RefinedRows.Row21180.checked RefinedRows.Row21180.margin.2

private theorem row21232 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 21232 21280 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row21232.geometry errors prefixError
    (hi:=21280) (picked:=RefinedRows.Row21232.picked) (price:=RefinedRows.Row21232.price)
    (roughWord:=445185323075) (marks:=430818226927)
    (refined_row_large (by decide : 13000 ≤ 21232) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row21232.rough_checked RefinedRows.Row21232.word_checked RefinedRows.Row21232.checked RefinedRows.Row21232.margin.2

private theorem row21280 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 21280 21328 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row21280.geometry errors prefixError
    (hi:=21328) (picked:=RefinedRows.Row21280.picked) (price:=RefinedRows.Row21280.price)
    (roughWord:=445185323075) (marks:=430877729670)
    (refined_row_large (by decide : 13000 ≤ 21280) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row21280.rough_checked RefinedRows.Row21280.word_checked RefinedRows.Row21280.checked RefinedRows.Row21280.margin.2

private theorem row21328 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 21328 21376 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row21328.geometry errors prefixError
    (hi:=21376) (picked:=RefinedRows.Row21328.picked) (price:=RefinedRows.Row21328.price)
    (roughWord:=445185323075) (marks:=430936611538)
    (refined_row_large (by decide : 13000 ≤ 21328) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row21328.rough_checked RefinedRows.Row21328.word_checked RefinedRows.Row21328.checked RefinedRows.Row21328.margin.2

private theorem row21376 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 21376 21420 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row21376.geometry errors prefixError
    (hi:=21420) (picked:=RefinedRows.Row21376.picked) (price:=RefinedRows.Row21376.price)
    (roughWord:=445185323075) (marks:=430901804010)
    (refined_row_large (by decide : 13000 ≤ 21376) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row21376.rough_checked RefinedRows.Row21376.word_checked RefinedRows.Row21376.checked RefinedRows.Row21376.margin.2

theorem refined_errors_through_21420 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13000 21420 n) : HoldsAt n := by
  by_cases before20788 : (n+1)^128 ≤ 2^20788
  · exact refined_errors_through_20788 errors prefixError ⟨row.1,before20788⟩
  by_cases before20848 : (n+1)^128 ≤ 2^20848
  · exact row20788 errors prefixError ⟨(lt_of_not_ge before20788).le,before20848⟩
  by_cases before20908 : (n+1)^128 ≤ 2^20908
  · exact row20848 errors prefixError ⟨(lt_of_not_ge before20848).le,before20908⟩
  by_cases before20964 : (n+1)^128 ≤ 2^20964
  · exact row20908 errors prefixError ⟨(lt_of_not_ge before20908).le,before20964⟩
  by_cases before21020 : (n+1)^128 ≤ 2^21020
  · exact row20964 errors prefixError ⟨(lt_of_not_ge before20964).le,before21020⟩
  by_cases before21076 : (n+1)^128 ≤ 2^21076
  · exact row21020 errors prefixError ⟨(lt_of_not_ge before21020).le,before21076⟩
  by_cases before21128 : (n+1)^128 ≤ 2^21128
  · exact row21076 errors prefixError ⟨(lt_of_not_ge before21076).le,before21128⟩
  by_cases before21180 : (n+1)^128 ≤ 2^21180
  · exact row21128 errors prefixError ⟨(lt_of_not_ge before21128).le,before21180⟩
  by_cases before21232 : (n+1)^128 ≤ 2^21232
  · exact row21180 errors prefixError ⟨(lt_of_not_ge before21180).le,before21232⟩
  by_cases before21280 : (n+1)^128 ≤ 2^21280
  · exact row21232 errors prefixError ⟨(lt_of_not_ge before21232).le,before21280⟩
  by_cases before21328 : (n+1)^128 ≤ 2^21328
  · exact row21280 errors prefixError ⟨(lt_of_not_ge before21280).le,before21328⟩
  by_cases before21376 : (n+1)^128 ≤ 2^21376
  · exact row21328 errors prefixError ⟨(lt_of_not_ge before21328).le,before21376⟩
  exact row21376 errors prefixError ⟨(lt_of_not_ge before21376).le,row.2⟩

#print axioms refined_errors_through_21420

end OppermannP2.HalfJoint
