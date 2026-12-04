import OppermannP2.HalfJointRefinedErrorsThrough22196
import OppermannP2.HalfJointRefinedRows22196To22292
import OppermannP2.HalfJointRefinedRows22292To22376

namespace OppermannP2.HalfJoint

open FirstClamped.Refined (GroupErrorBound)
open HalfGreaves (MarkPrefixBound)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 24000


private theorem row22196 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22196 22220 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22196.geometry errors prefixError
    (hi:=22220) (picked:=RefinedRows.Row22196.picked) (price:=RefinedRows.Row22196.price)
    (roughWord:=445185323076) (marks:=431451672934)
    (refined_row_large (by decide : 13000 ≤ 22196) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22196.rough_checked RefinedRows.Row22196.word_checked RefinedRows.Row22196.checked RefinedRows.Row22196.margin.2

private theorem row22220 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22220 22244 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22220.geometry errors prefixError
    (hi:=22244) (picked:=RefinedRows.Row22220.picked) (price:=RefinedRows.Row22220.price)
    (roughWord:=445185323076) (marks:=431480625147)
    (refined_row_large (by decide : 13000 ≤ 22220) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22220.rough_checked RefinedRows.Row22220.word_checked RefinedRows.Row22220.checked RefinedRows.Row22220.margin.2

private theorem row22244 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22244 22268 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22244.geometry errors prefixError
    (hi:=22268) (picked:=RefinedRows.Row22244.picked) (price:=RefinedRows.Row22244.price)
    (roughWord:=445185323076) (marks:=431509333502)
    (refined_row_large (by decide : 13000 ≤ 22244) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22244.rough_checked RefinedRows.Row22244.word_checked RefinedRows.Row22244.checked RefinedRows.Row22244.margin.2

private theorem row22268 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22268 22292 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22268.geometry errors prefixError
    (hi:=22292) (picked:=RefinedRows.Row22268.picked) (price:=RefinedRows.Row22268.price)
    (roughWord:=445185323076) (marks:=431537793719)
    (refined_row_large (by decide : 13000 ≤ 22268) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22268.rough_checked RefinedRows.Row22268.word_checked RefinedRows.Row22268.checked RefinedRows.Row22268.margin.2

private theorem row22292 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22292 22316 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22292.geometry errors prefixError
    (hi:=22316) (picked:=RefinedRows.Row22292.picked) (price:=RefinedRows.Row22292.price)
    (roughWord:=445185323076) (marks:=431566009222)
    (refined_row_large (by decide : 13000 ≤ 22292) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22292.rough_checked RefinedRows.Row22292.word_checked RefinedRows.Row22292.checked RefinedRows.Row22292.margin.2

private theorem row22316 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22316 22336 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22316.geometry errors prefixError
    (hi:=22336) (picked:=RefinedRows.Row22316.picked) (price:=RefinedRows.Row22316.price)
    (roughWord:=445185323076) (marks:=431508599025)
    (refined_row_large (by decide : 13000 ≤ 22316) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22316.rough_checked RefinedRows.Row22316.word_checked RefinedRows.Row22316.checked RefinedRows.Row22316.margin.2

private theorem row22336 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22336 22356 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22336.geometry errors prefixError
    (hi:=22356) (picked:=RefinedRows.Row22336.picked) (price:=RefinedRows.Row22336.price)
    (roughWord:=445185323076) (marks:=431531952011)
    (refined_row_large (by decide : 13000 ≤ 22336) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22336.rough_checked RefinedRows.Row22336.word_checked RefinedRows.Row22336.checked RefinedRows.Row22336.margin.2

private theorem row22356 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 22356 22376 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row22356.geometry errors prefixError
    (hi:=22376) (picked:=RefinedRows.Row22356.picked) (price:=RefinedRows.Row22356.price)
    (roughWord:=445185323076) (marks:=431555402228)
    (refined_row_large (by decide : 13000 ≤ 22356) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row22356.rough_checked RefinedRows.Row22356.word_checked RefinedRows.Row22356.checked RefinedRows.Row22356.margin.2

theorem refined_errors_through_22376 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13000 22376 n) : HoldsAt n := by
  by_cases before22196 : (n+1)^128 ≤ 2^22196
  · exact refined_errors_through_22196 errors prefixError ⟨row.1,before22196⟩
  by_cases before22220 : (n+1)^128 ≤ 2^22220
  · exact row22196 errors prefixError ⟨(lt_of_not_ge before22196).le,before22220⟩
  by_cases before22244 : (n+1)^128 ≤ 2^22244
  · exact row22220 errors prefixError ⟨(lt_of_not_ge before22220).le,before22244⟩
  by_cases before22268 : (n+1)^128 ≤ 2^22268
  · exact row22244 errors prefixError ⟨(lt_of_not_ge before22244).le,before22268⟩
  by_cases before22292 : (n+1)^128 ≤ 2^22292
  · exact row22268 errors prefixError ⟨(lt_of_not_ge before22268).le,before22292⟩
  by_cases before22316 : (n+1)^128 ≤ 2^22316
  · exact row22292 errors prefixError ⟨(lt_of_not_ge before22292).le,before22316⟩
  by_cases before22336 : (n+1)^128 ≤ 2^22336
  · exact row22316 errors prefixError ⟨(lt_of_not_ge before22316).le,before22336⟩
  by_cases before22356 : (n+1)^128 ≤ 2^22356
  · exact row22336 errors prefixError ⟨(lt_of_not_ge before22336).le,before22356⟩
  exact row22356 errors prefixError ⟨(lt_of_not_ge before22356).le,row.2⟩

#print axioms refined_errors_through_22376

end OppermannP2.HalfJoint
