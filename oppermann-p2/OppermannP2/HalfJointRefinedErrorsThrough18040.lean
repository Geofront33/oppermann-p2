import OppermannP2.HalfJointRefinedErrorsThrough17580
import OppermannP2.HalfJointRefinedRows17096To17580
import OppermannP2.HalfJointRefinedRows17580To18040

namespace OppermannP2.HalfJoint

open FirstClamped.Refined (GroupErrorBound)
open HalfGreaves (MarkPrefixBound)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 24000


private theorem row17580 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 17580 17696 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row17580.geometry errors prefixError
    (hi:=17696) (picked:=RefinedRows.Row17580.picked) (price:=RefinedRows.Row17580.price)
    (roughWord:=445185320326) (marks:=427811373771)
    (refined_row_large (by decide : 13000 ≤ 17580) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row17580.rough_checked RefinedRows.Row17580.word_checked RefinedRows.Row17580.checked RefinedRows.Row17580.margin.2

private theorem row17696 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 17696 17812 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row17696.geometry errors prefixError
    (hi:=17812) (picked:=RefinedRows.Row17696.picked) (price:=RefinedRows.Row17696.price)
    (roughWord:=445185320823) (marks:=427985977542)
    (refined_row_large (by decide : 13000 ≤ 17696) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row17696.rough_checked RefinedRows.Row17696.word_checked RefinedRows.Row17696.checked RefinedRows.Row17696.margin.2

private theorem row17812 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 17812 17928 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row17812.geometry errors prefixError
    (hi:=17928) (picked:=RefinedRows.Row17812.picked) (price:=RefinedRows.Row17812.price)
    (roughWord:=445185321227) (marks:=428157869890)
    (refined_row_large (by decide : 13000 ≤ 17812) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row17812.rough_checked RefinedRows.Row17812.word_checked RefinedRows.Row17812.checked RefinedRows.Row17812.margin.2

private theorem row17928 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 17928 18040 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row17928.geometry errors prefixError
    (hi:=18040) (picked:=RefinedRows.Row17928.picked) (price:=RefinedRows.Row17928.price)
    (roughWord:=445185321568) (marks:=428165160155)
    (refined_row_large (by decide : 13000 ≤ 17928) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row17928.rough_checked RefinedRows.Row17928.word_checked RefinedRows.Row17928.checked RefinedRows.Row17928.margin.2

theorem refined_errors_through_18040 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13000 18040 n) : HoldsAt n := by
  by_cases before17580 : (n+1)^128 ≤ 2^17580
  · exact refined_errors_through_17580 errors prefixError ⟨row.1,before17580⟩
  by_cases before17696 : (n+1)^128 ≤ 2^17696
  · exact row17580 errors prefixError ⟨(lt_of_not_ge before17580).le,before17696⟩
  by_cases before17812 : (n+1)^128 ≤ 2^17812
  · exact row17696 errors prefixError ⟨(lt_of_not_ge before17696).le,before17812⟩
  by_cases before17928 : (n+1)^128 ≤ 2^17928
  · exact row17812 errors prefixError ⟨(lt_of_not_ge before17812).le,before17928⟩
  exact row17928 errors prefixError ⟨(lt_of_not_ge before17928).le,row.2⟩

#print axioms refined_errors_through_18040

end OppermannP2.HalfJoint
