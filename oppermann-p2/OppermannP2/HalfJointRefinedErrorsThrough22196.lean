import OppermannP2.HalfJointRefinedErrorsThrough22016
import OppermannP2.HalfJointRefinedRows22016To22128
import OppermannP2.HalfJointRefinedRows22128To22196

namespace OppermannP2.HalfJoint

open FirstClamped.Refined (GroupErrorBound)
open HalfGreaves (MarkPrefixBound)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 24000


private theorem row22016 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22016 22044 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22016.geometry errors prefixError
    (hi:=22044) (picked:=RefinedRows.Row22016.picked) (price:=RefinedRows.Row22016.price)
    (roughWord:=445185323076) (marks:=431323359722)
    (refined_row_large (by decide : 13000 ≤ 22016) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22016.rough_checked RefinedRows.Row22016.word_checked RefinedRows.Row22016.checked RefinedRows.Row22016.margin.2

private theorem row22044 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22044 22072 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22044.geometry errors prefixError
    (hi:=22072) (picked:=RefinedRows.Row22044.picked) (price:=RefinedRows.Row22044.price)
    (roughWord:=445185323076) (marks:=431356744536)
    (refined_row_large (by decide : 13000 ≤ 22044) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22044.rough_checked RefinedRows.Row22044.word_checked RefinedRows.Row22044.checked RefinedRows.Row22044.margin.2

private theorem row22072 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22072 22100 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22072.geometry errors prefixError
    (hi:=22100) (picked:=RefinedRows.Row22072.picked) (price:=RefinedRows.Row22072.price)
    (roughWord:=445185323076) (marks:=431389821388)
    (refined_row_large (by decide : 13000 ≤ 22072) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22072.rough_checked RefinedRows.Row22072.word_checked RefinedRows.Row22072.checked RefinedRows.Row22072.margin.2

private theorem row22100 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22100 22128 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22100.geometry errors prefixError
    (hi:=22128) (picked:=RefinedRows.Row22100.picked) (price:=RefinedRows.Row22100.price)
    (roughWord:=445185323076) (marks:=431422981833)
    (refined_row_large (by decide : 13000 ≤ 22100) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22100.rough_checked RefinedRows.Row22100.word_checked RefinedRows.Row22100.checked RefinedRows.Row22100.margin.2

private theorem row22128 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22128 22156 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22128.geometry errors prefixError
    (hi:=22156) (picked:=RefinedRows.Row22128.picked) (price:=RefinedRows.Row22128.price)
    (roughWord:=445185323076) (marks:=431456339301)
    (refined_row_large (by decide : 13000 ≤ 22128) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22128.rough_checked RefinedRows.Row22128.word_checked RefinedRows.Row22128.checked RefinedRows.Row22128.margin.2

private theorem row22156 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22156 22180 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22156.geometry errors prefixError
    (hi:=22180) (picked:=RefinedRows.Row22156.picked) (price:=RefinedRows.Row22156.price)
    (roughWord:=445185323076) (marks:=431403171174)
    (refined_row_large (by decide : 13000 ≤ 22156) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22156.rough_checked RefinedRows.Row22156.word_checked RefinedRows.Row22156.checked RefinedRows.Row22156.margin.2

private theorem row22180 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22180 22196 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22180.geometry errors prefixError
    (hi:=22196) (picked:=RefinedRows.Row22180.picked) (price:=RefinedRows.Row22180.price)
    (roughWord:=445185323076) (marks:=431260090690)
    (refined_row_large (by decide : 13000 ≤ 22180) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22180.rough_checked RefinedRows.Row22180.word_checked RefinedRows.Row22180.checked RefinedRows.Row22180.margin.2

theorem refined_errors_through_22196 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13000 22196 n) : HoldsAt n := by
  by_cases before22016 : (n+1)^128 ≤ 2^22016
  · exact refined_errors_through_22016 errors prefixError ⟨row.1,before22016⟩
  by_cases before22044 : (n+1)^128 ≤ 2^22044
  · exact row22016 errors prefixError ⟨(lt_of_not_ge before22016).le,before22044⟩
  by_cases before22072 : (n+1)^128 ≤ 2^22072
  · exact row22044 errors prefixError ⟨(lt_of_not_ge before22044).le,before22072⟩
  by_cases before22100 : (n+1)^128 ≤ 2^22100
  · exact row22072 errors prefixError ⟨(lt_of_not_ge before22072).le,before22100⟩
  by_cases before22128 : (n+1)^128 ≤ 2^22128
  · exact row22100 errors prefixError ⟨(lt_of_not_ge before22100).le,before22128⟩
  by_cases before22156 : (n+1)^128 ≤ 2^22156
  · exact row22128 errors prefixError ⟨(lt_of_not_ge before22128).le,before22156⟩
  by_cases before22180 : (n+1)^128 ≤ 2^22180
  · exact row22156 errors prefixError ⟨(lt_of_not_ge before22156).le,before22180⟩
  exact row22180 errors prefixError ⟨(lt_of_not_ge before22180).le,row.2⟩

#print axioms refined_errors_through_22196

end OppermannP2.HalfJoint
