import OppermannP2.HalfJointRefinedErrorsThrough19952
import OppermannP2.HalfJointRefinedRows19952To20256
import OppermannP2.HalfJointRefinedRows20256To20536
import OppermannP2.HalfJointRefinedRows20536To20788

namespace OppermannP2.HalfJoint

open FirstClamped.Refined (GroupErrorBound)
open HalfGreaves (MarkPrefixBound)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 24000


private theorem row19952 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 19952 20032 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row19952.geometry errors prefixError
    (hi:=20032) (picked:=RefinedRows.Row19952.picked) (price:=RefinedRows.Row19952.price)
    (roughWord:=445185323039) (marks:=429980438996)
    (refined_row_large (by decide : 13000 ≤ 19952) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row19952.rough_checked RefinedRows.Row19952.word_checked RefinedRows.Row19952.checked RefinedRows.Row19952.margin.2

private theorem row20032 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 20032 20108 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row20032.geometry errors prefixError
    (hi:=20108) (picked:=RefinedRows.Row20032.picked) (price:=RefinedRows.Row20032.price)
    (roughWord:=445185323042) (marks:=429976491707)
    (refined_row_large (by decide : 13000 ≤ 20032) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row20032.rough_checked RefinedRows.Row20032.word_checked RefinedRows.Row20032.checked RefinedRows.Row20032.margin.2

private theorem row20108 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 20108 20184 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row20108.geometry errors prefixError
    (hi:=20184) (picked:=RefinedRows.Row20108.picked) (price:=RefinedRows.Row20108.price)
    (roughWord:=445185323047) (marks:=430077163865)
    (refined_row_large (by decide : 13000 ≤ 20108) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row20108.rough_checked RefinedRows.Row20108.word_checked RefinedRows.Row20108.checked RefinedRows.Row20108.margin.2

private theorem row20184 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 20184 20256 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row20184.geometry errors prefixError
    (hi:=20256) (picked:=RefinedRows.Row20184.picked) (price:=RefinedRows.Row20184.price)
    (roughWord:=445185323052) (marks:=430072888433)
    (refined_row_large (by decide : 13000 ≤ 20184) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row20184.rough_checked RefinedRows.Row20184.word_checked RefinedRows.Row20184.checked RefinedRows.Row20184.margin.2

private theorem row20256 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 20256 20328 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row20256.geometry errors prefixError
    (hi:=20328) (picked:=RefinedRows.Row20256.picked) (price:=RefinedRows.Row20256.price)
    (roughWord:=445185323056) (marks:=430167230349)
    (refined_row_large (by decide : 13000 ≤ 20256) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row20256.rough_checked RefinedRows.Row20256.word_checked RefinedRows.Row20256.checked RefinedRows.Row20256.margin.2

private theorem row20328 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 20328 20400 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row20328.geometry errors prefixError
    (hi:=20400) (picked:=RefinedRows.Row20328.picked) (price:=RefinedRows.Row20328.price)
    (roughWord:=445185323060) (marks:=430260412507)
    (refined_row_large (by decide : 13000 ≤ 20328) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row20328.rough_checked RefinedRows.Row20328.word_checked RefinedRows.Row20328.checked RefinedRows.Row20328.margin.2

private theorem row20400 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 20400 20468 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row20400.geometry errors prefixError
    (hi:=20468) (picked:=RefinedRows.Row20400.picked) (price:=RefinedRows.Row20400.price)
    (roughWord:=445185323060) (marks:=430251257107)
    (refined_row_large (by decide : 13000 ≤ 20400) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row20400.rough_checked RefinedRows.Row20400.word_checked RefinedRows.Row20400.checked RefinedRows.Row20400.margin.2

private theorem row20468 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 20468 20536 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row20468.geometry errors prefixError
    (hi:=20536) (picked:=RefinedRows.Row20468.picked) (price:=RefinedRows.Row20468.price)
    (roughWord:=445185323062) (marks:=430340451327)
    (refined_row_large (by decide : 13000 ≤ 20468) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row20468.rough_checked RefinedRows.Row20468.word_checked RefinedRows.Row20468.checked RefinedRows.Row20468.margin.2

private theorem row20536 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 20536 20600 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row20536.geometry errors prefixError
    (hi:=20600) (picked:=RefinedRows.Row20536.picked) (price:=RefinedRows.Row20536.price)
    (roughWord:=445185323066) (marks:=430324857130)
    (refined_row_large (by decide : 13000 ≤ 20536) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row20536.rough_checked RefinedRows.Row20536.word_checked RefinedRows.Row20536.checked RefinedRows.Row20536.margin.2

private theorem row20600 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 20600 20664 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row20600.geometry errors prefixError
    (hi:=20664) (picked:=RefinedRows.Row20600.picked) (price:=RefinedRows.Row20600.price)
    (roughWord:=445185323067) (marks:=430407250662)
    (refined_row_large (by decide : 13000 ≤ 20600) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row20600.rough_checked RefinedRows.Row20600.word_checked RefinedRows.Row20600.checked RefinedRows.Row20600.margin.2

private theorem row20664 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 20664 20728 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row20664.geometry errors prefixError
    (hi:=20728) (picked:=RefinedRows.Row20664.picked) (price:=RefinedRows.Row20664.price)
    (roughWord:=445185323068) (marks:=430490748189)
    (refined_row_large (by decide : 13000 ≤ 20664) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row20664.rough_checked RefinedRows.Row20664.word_checked RefinedRows.Row20664.checked RefinedRows.Row20664.margin.2

private theorem row20728 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 20728 20788 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row20728.geometry errors prefixError
    (hi:=20788) (picked:=RefinedRows.Row20728.picked) (price:=RefinedRows.Row20728.price)
    (roughWord:=445185323069) (marks:=430472599862)
    (refined_row_large (by decide : 13000 ≤ 20728) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row20728.rough_checked RefinedRows.Row20728.word_checked RefinedRows.Row20728.checked RefinedRows.Row20728.margin.2

theorem refined_errors_through_20788 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13000 20788 n) : HoldsAt n := by
  by_cases before19952 : (n+1)^128 ≤ 2^19952
  · exact refined_errors_through_19952 errors prefixError ⟨row.1,before19952⟩
  by_cases before20032 : (n+1)^128 ≤ 2^20032
  · exact row19952 errors prefixError ⟨(lt_of_not_ge before19952).le,before20032⟩
  by_cases before20108 : (n+1)^128 ≤ 2^20108
  · exact row20032 errors prefixError ⟨(lt_of_not_ge before20032).le,before20108⟩
  by_cases before20184 : (n+1)^128 ≤ 2^20184
  · exact row20108 errors prefixError ⟨(lt_of_not_ge before20108).le,before20184⟩
  by_cases before20256 : (n+1)^128 ≤ 2^20256
  · exact row20184 errors prefixError ⟨(lt_of_not_ge before20184).le,before20256⟩
  by_cases before20328 : (n+1)^128 ≤ 2^20328
  · exact row20256 errors prefixError ⟨(lt_of_not_ge before20256).le,before20328⟩
  by_cases before20400 : (n+1)^128 ≤ 2^20400
  · exact row20328 errors prefixError ⟨(lt_of_not_ge before20328).le,before20400⟩
  by_cases before20468 : (n+1)^128 ≤ 2^20468
  · exact row20400 errors prefixError ⟨(lt_of_not_ge before20400).le,before20468⟩
  by_cases before20536 : (n+1)^128 ≤ 2^20536
  · exact row20468 errors prefixError ⟨(lt_of_not_ge before20468).le,before20536⟩
  by_cases before20600 : (n+1)^128 ≤ 2^20600
  · exact row20536 errors prefixError ⟨(lt_of_not_ge before20536).le,before20600⟩
  by_cases before20664 : (n+1)^128 ≤ 2^20664
  · exact row20600 errors prefixError ⟨(lt_of_not_ge before20600).le,before20664⟩
  by_cases before20728 : (n+1)^128 ≤ 2^20728
  · exact row20664 errors prefixError ⟨(lt_of_not_ge before20664).le,before20728⟩
  exact row20728 errors prefixError ⟨(lt_of_not_ge before20728).le,row.2⟩

#print axioms refined_errors_through_20788

end OppermannP2.HalfJoint
