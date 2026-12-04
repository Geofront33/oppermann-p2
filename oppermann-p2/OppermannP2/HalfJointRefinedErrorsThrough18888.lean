import OppermannP2.HalfJointRefinedErrorsThrough18476
import OppermannP2.HalfJointRefinedRows17096To17580
import OppermannP2.HalfJointRefinedRows17580To18040
import OppermannP2.HalfJointRefinedRows18040To18476
import OppermannP2.HalfJointRefinedRows18476To18888

namespace OppermannP2.HalfJoint

open FirstClamped.Refined (GroupErrorBound)
open HalfGreaves (MarkPrefixBound)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 24000


private theorem row18476 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 18476 18580 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row18476.geometry errors prefixError
    (hi:=18580) (picked:=RefinedRows.Row18476.picked) (price:=RefinedRows.Row18476.price)
    (roughWord:=445185322495) (marks:=428663327888)
    (refined_row_large (by decide : 13000 ≤ 18476) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row18476.rough_checked RefinedRows.Row18476.word_checked RefinedRows.Row18476.checked RefinedRows.Row18476.margin.2

private theorem row18580 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 18580 18684 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row18580.geometry errors prefixError
    (hi:=18684) (picked:=RefinedRows.Row18580.picked) (price:=RefinedRows.Row18580.price)
    (roughWord:=445185322594) (marks:=428812304712)
    (refined_row_large (by decide : 13000 ≤ 18580) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row18580.rough_checked RefinedRows.Row18580.word_checked RefinedRows.Row18580.checked RefinedRows.Row18580.margin.2

private theorem row18684 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 18684 18788 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row18684.geometry errors prefixError
    (hi:=18788) (picked:=RefinedRows.Row18684.picked) (price:=RefinedRows.Row18684.price)
    (roughWord:=445185322667) (marks:=428961984796)
    (refined_row_large (by decide : 13000 ≤ 18684) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row18684.rough_checked RefinedRows.Row18684.word_checked RefinedRows.Row18684.checked RefinedRows.Row18684.margin.2

private theorem row18788 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 18788 18888 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row18788.geometry errors prefixError
    (hi:=18888) (picked:=RefinedRows.Row18788.picked) (price:=RefinedRows.Row18788.price)
    (roughWord:=445185322738) (marks:=428966708228)
    (refined_row_large (by decide : 13000 ≤ 18788) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row18788.rough_checked RefinedRows.Row18788.word_checked RefinedRows.Row18788.checked RefinedRows.Row18788.margin.2

theorem refined_errors_through_18888 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13000 18888 n) : HoldsAt n := by
  by_cases before18476 : (n+1)^128 ≤ 2^18476
  · exact refined_errors_through_18476 errors prefixError ⟨row.1,before18476⟩
  by_cases before18580 : (n+1)^128 ≤ 2^18580
  · exact row18476 errors prefixError ⟨(lt_of_not_ge before18476).le,before18580⟩
  by_cases before18684 : (n+1)^128 ≤ 2^18684
  · exact row18580 errors prefixError ⟨(lt_of_not_ge before18580).le,before18684⟩
  by_cases before18788 : (n+1)^128 ≤ 2^18788
  · exact row18684 errors prefixError ⟨(lt_of_not_ge before18684).le,before18788⟩
  exact row18788 errors prefixError ⟨(lt_of_not_ge before18788).le,row.2⟩

#print axioms refined_errors_through_18888

end OppermannP2.HalfJoint
