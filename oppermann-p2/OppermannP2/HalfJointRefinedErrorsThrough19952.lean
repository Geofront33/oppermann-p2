import OppermannP2.HalfJointRefinedErrorsThrough19624
import OppermannP2.HalfJointRefinedRows18888To19268
import OppermannP2.HalfJointRefinedRows19268To19624
import OppermannP2.HalfJointRefinedRows19624To19952

namespace OppermannP2.HalfJoint

open FirstClamped.Refined (GroupErrorBound)
open HalfGreaves (MarkPrefixBound)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 24000


private theorem row19624 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 19624 19708 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row19624.geometry errors prefixError
    (hi:=19708) (picked:=RefinedRows.Row19624.picked) (price:=RefinedRows.Row19624.price)
    (roughWord:=445185323004) (marks:=429655631411)
    (refined_row_large (by decide : 13000 ≤ 19624) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row19624.rough_checked RefinedRows.Row19624.word_checked RefinedRows.Row19624.checked RefinedRows.Row19624.margin.2

private theorem row19708 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 19708 19792 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row19708.geometry errors prefixError
    (hi:=19792) (picked:=RefinedRows.Row19708.picked) (price:=RefinedRows.Row19708.price)
    (roughWord:=445185323012) (marks:=429770310144)
    (refined_row_large (by decide : 13000 ≤ 19708) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row19708.rough_checked RefinedRows.Row19708.word_checked RefinedRows.Row19708.checked RefinedRows.Row19708.margin.2

private theorem row19792 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 19792 19872 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row19792.geometry errors prefixError
    (hi:=19872) (picked:=RefinedRows.Row19792.picked) (price:=RefinedRows.Row19792.price)
    (roughWord:=445185323025) (marks:=429764353789)
    (refined_row_large (by decide : 13000 ≤ 19792) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row19792.rough_checked RefinedRows.Row19792.word_checked RefinedRows.Row19792.checked RefinedRows.Row19792.margin.2

private theorem row19872 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 19872 19952 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row19872.geometry errors prefixError
    (hi:=19952) (picked:=RefinedRows.Row19872.picked) (price:=RefinedRows.Row19872.price)
    (roughWord:=445185323032) (marks:=429872455483)
    (refined_row_large (by decide : 13000 ≤ 19872) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row19872.rough_checked RefinedRows.Row19872.word_checked RefinedRows.Row19872.checked RefinedRows.Row19872.margin.2

theorem refined_errors_through_19952 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13000 19952 n) : HoldsAt n := by
  by_cases before19624 : (n+1)^128 ≤ 2^19624
  · exact refined_errors_through_19624 errors prefixError ⟨row.1,before19624⟩
  by_cases before19708 : (n+1)^128 ≤ 2^19708
  · exact row19624 errors prefixError ⟨(lt_of_not_ge before19624).le,before19708⟩
  by_cases before19792 : (n+1)^128 ≤ 2^19792
  · exact row19708 errors prefixError ⟨(lt_of_not_ge before19708).le,before19792⟩
  by_cases before19872 : (n+1)^128 ≤ 2^19872
  · exact row19792 errors prefixError ⟨(lt_of_not_ge before19792).le,before19872⟩
  exact row19872 errors prefixError ⟨(lt_of_not_ge before19872).le,row.2⟩

#print axioms refined_errors_through_19952

end OppermannP2.HalfJoint
