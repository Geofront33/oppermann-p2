import OppermannP2.HalfJointRefinedErrorsThrough18040
import OppermannP2.HalfJointRefinedRows17096To17580
import OppermannP2.HalfJointRefinedRows17580To18040
import OppermannP2.HalfJointRefinedRows18040To18476

namespace OppermannP2.HalfJoint

open FirstClamped.Refined (GroupErrorBound)
open HalfGreaves (MarkPrefixBound)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 24000


private theorem row18040 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 18040 18152 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row18040.geometry errors prefixError
    (hi:=18152) (picked:=RefinedRows.Row18040.picked) (price:=RefinedRows.Row18040.price)
    (roughWord:=445185321839) (marks:=428328695146)
    (refined_row_large (by decide : 13000 ≤ 18040) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row18040.rough_checked RefinedRows.Row18040.word_checked RefinedRows.Row18040.checked RefinedRows.Row18040.margin.2

private theorem row18152 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 18152 18260 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row18152.geometry errors prefixError
    (hi:=18260) (picked:=RefinedRows.Row18152.picked) (price:=RefinedRows.Row18152.price)
    (roughWord:=445185322051) (marks:=428342383079)
    (refined_row_large (by decide : 13000 ≤ 18152) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row18152.rough_checked RefinedRows.Row18152.word_checked RefinedRows.Row18152.checked RefinedRows.Row18152.margin.2

private theorem row18260 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 18260 18368 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row18260.geometry errors prefixError
    (hi:=18368) (picked:=RefinedRows.Row18260.picked) (price:=RefinedRows.Row18260.price)
    (roughWord:=445185322226) (marks:=428498432765)
    (refined_row_large (by decide : 13000 ≤ 18260) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row18260.rough_checked RefinedRows.Row18260.word_checked RefinedRows.Row18260.checked RefinedRows.Row18260.margin.2

private theorem row18368 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 18368 18476 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row18368.geometry errors prefixError
    (hi:=18476) (picked:=RefinedRows.Row18368.picked) (price:=RefinedRows.Row18368.price)
    (roughWord:=445185322369) (marks:=428656546086)
    (refined_row_large (by decide : 13000 ≤ 18368) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row18368.rough_checked RefinedRows.Row18368.word_checked RefinedRows.Row18368.checked RefinedRows.Row18368.margin.2

theorem refined_errors_through_18476 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13000 18476 n) : HoldsAt n := by
  by_cases before18040 : (n+1)^128 ≤ 2^18040
  · exact refined_errors_through_18040 errors prefixError ⟨row.1,before18040⟩
  by_cases before18152 : (n+1)^128 ≤ 2^18152
  · exact row18040 errors prefixError ⟨(lt_of_not_ge before18040).le,before18152⟩
  by_cases before18260 : (n+1)^128 ≤ 2^18260
  · exact row18152 errors prefixError ⟨(lt_of_not_ge before18152).le,before18260⟩
  by_cases before18368 : (n+1)^128 ≤ 2^18368
  · exact row18260 errors prefixError ⟨(lt_of_not_ge before18260).le,before18368⟩
  exact row18368 errors prefixError ⟨(lt_of_not_ge before18368).le,row.2⟩

#print axioms refined_errors_through_18476

end OppermannP2.HalfJoint
