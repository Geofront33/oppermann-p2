import OppermannP2.HalfJointRefinedErrorsThrough16840
import OppermannP2.HalfJointRefinedRows16840To17096

namespace OppermannP2.HalfJoint

open FirstClamped.Refined (GroupErrorBound)
open HalfGreaves (MarkPrefixBound)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 24000


private theorem row16840 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 16840 16904 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row16840.geometry errors prefixError
    (hi:=16904) (picked:=RefinedRows.Row16840.picked) (price:=RefinedRows.Row16840.price)
    (roughWord:=445185313390) (marks:=424579263461)
    (refined_row_large (by decide : 13000 ≤ 16840) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row16840.rough_checked RefinedRows.Row16840.word_checked RefinedRows.Row16840.checked RefinedRows.Row16840.margin.2

private theorem row16904 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 16904 16968 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row16904.geometry errors prefixError
    (hi:=16968) (picked:=RefinedRows.Row16904.picked) (price:=RefinedRows.Row16904.price)
    (roughWord:=445185314385) (marks:=424695126857)
    (refined_row_large (by decide : 13000 ≤ 16904) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row16904.rough_checked RefinedRows.Row16904.word_checked RefinedRows.Row16904.checked RefinedRows.Row16904.margin.2

private theorem row16968 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 16968 17032 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row16968.geometry errors prefixError
    (hi:=17032) (picked:=RefinedRows.Row16968.picked) (price:=RefinedRows.Row16968.price)
    (roughWord:=445185315286) (marks:=424808578367)
    (refined_row_large (by decide : 13000 ≤ 16968) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row16968.rough_checked RefinedRows.Row16968.word_checked RefinedRows.Row16968.checked RefinedRows.Row16968.margin.2

private theorem row17032 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 17032 17096 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row17032.geometry errors prefixError
    (hi:=17096) (picked:=RefinedRows.Row17032.picked) (price:=RefinedRows.Row17032.price)
    (roughWord:=445185316085) (marks:=424923256585)
    (refined_row_large (by decide : 13000 ≤ 17032) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row17032.rough_checked RefinedRows.Row17032.word_checked RefinedRows.Row17032.checked RefinedRows.Row17032.margin.2

theorem refined_errors_through_17096 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13000 17096 n) : HoldsAt n := by
  by_cases before16840 : (n+1)^128 ≤ 2^16840
  · exact refined_errors_through_16840 errors prefixError ⟨row.1,before16840⟩
  by_cases before16904 : (n+1)^128 ≤ 2^16904
  · exact row16840 errors prefixError ⟨(lt_of_not_ge before16840).le,before16904⟩
  by_cases before16968 : (n+1)^128 ≤ 2^16968
  · exact row16904 errors prefixError ⟨(lt_of_not_ge before16904).le,before16968⟩
  by_cases before17032 : (n+1)^128 ≤ 2^17032
  · exact row16968 errors prefixError ⟨(lt_of_not_ge before16968).le,before17032⟩
  exact row17032 errors prefixError ⟨(lt_of_not_ge before17032).le,row.2⟩

#print axioms refined_errors_through_17096

end OppermannP2.HalfJoint
