import OppermannP2.HalfJointRefinedErrorsThrough18888
import OppermannP2.HalfJointRefinedRows18888To19268

namespace OppermannP2.HalfJoint

open FirstClamped.Refined (GroupErrorBound)
open HalfGreaves (MarkPrefixBound)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 24000


private theorem row18888 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 18888 18984 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row18888.geometry errors prefixError
    (hi:=18984) (picked:=RefinedRows.Row18888.picked) (price:=RefinedRows.Row18888.price)
    (roughWord:=445185322794) (marks:=429017795547)
    (refined_row_large (by decide : 13000 ≤ 18888) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row18888.rough_checked RefinedRows.Row18888.word_checked RefinedRows.Row18888.checked RefinedRows.Row18888.margin.2

private theorem row18984 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 18984 19080 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row18984.geometry errors prefixError
    (hi:=19080) (picked:=RefinedRows.Row18984.picked) (price:=RefinedRows.Row18984.price)
    (roughWord:=445185322837) (marks:=429152368124)
    (refined_row_large (by decide : 13000 ≤ 18984) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row18984.rough_checked RefinedRows.Row18984.word_checked RefinedRows.Row18984.checked RefinedRows.Row18984.margin.2

private theorem row19080 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 19080 19176 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row19080.geometry errors prefixError
    (hi:=19176) (picked:=RefinedRows.Row19080.picked) (price:=RefinedRows.Row19080.price)
    (roughWord:=445185322873) (marks:=429285830968)
    (refined_row_large (by decide : 13000 ≤ 19080) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row19080.rough_checked RefinedRows.Row19080.word_checked RefinedRows.Row19080.checked RefinedRows.Row19080.margin.2

private theorem row19176 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 19176 19268 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row19176.geometry errors prefixError
    (hi:=19268) (picked:=RefinedRows.Row19176.picked) (price:=RefinedRows.Row19176.price)
    (roughWord:=445185322904) (marks:=429290598019)
    (refined_row_large (by decide : 13000 ≤ 19176) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row19176.rough_checked RefinedRows.Row19176.word_checked RefinedRows.Row19176.checked RefinedRows.Row19176.margin.2

theorem refined_errors_through_19268 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13000 19268 n) : HoldsAt n := by
  by_cases before18888 : (n+1)^128 ≤ 2^18888
  · exact refined_errors_through_18888 errors prefixError ⟨row.1,before18888⟩
  by_cases before18984 : (n+1)^128 ≤ 2^18984
  · exact row18888 errors prefixError ⟨(lt_of_not_ge before18888).le,before18984⟩
  by_cases before19080 : (n+1)^128 ≤ 2^19080
  · exact row18984 errors prefixError ⟨(lt_of_not_ge before18984).le,before19080⟩
  by_cases before19176 : (n+1)^128 ≤ 2^19176
  · exact row19080 errors prefixError ⟨(lt_of_not_ge before19080).le,before19176⟩
  exact row19176 errors prefixError ⟨(lt_of_not_ge before19176).le,row.2⟩

#print axioms refined_errors_through_19268

end OppermannP2.HalfJoint
