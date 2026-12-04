import OppermannP2.HalfJointRefinedErrorsThrough17096
import OppermannP2.HalfJointRefinedRows17096To17580

namespace OppermannP2.HalfJoint

open FirstClamped.Refined (GroupErrorBound)
open HalfGreaves (MarkPrefixBound)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 24000


private theorem row17096 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 17096 17220 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row17096.geometry errors prefixError
    (hi:=17220) (picked:=RefinedRows.Row17096.picked) (price:=RefinedRows.Row17096.price)
    (roughWord:=445185316803) (marks:=427445050442)
    (refined_row_large (by decide : 13000 ≤ 17096) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row17096.rough_checked RefinedRows.Row17096.word_checked RefinedRows.Row17096.checked RefinedRows.Row17096.margin.2

private theorem row17220 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 17220 17340 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row17220.geometry errors prefixError
    (hi:=17340) (picked:=RefinedRows.Row17220.picked) (price:=RefinedRows.Row17220.price)
    (roughWord:=445185317996) (marks:=427435772168)
    (refined_row_large (by decide : 13000 ≤ 17220) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row17220.rough_checked RefinedRows.Row17220.word_checked RefinedRows.Row17220.checked RefinedRows.Row17220.margin.2

private theorem row17340 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 17340 17460 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row17340.geometry errors prefixError
    (hi:=17460) (picked:=RefinedRows.Row17340.picked) (price:=RefinedRows.Row17340.price)
    (roughWord:=445185318931) (marks:=427620944167)
    (refined_row_large (by decide : 13000 ≤ 17340) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row17340.rough_checked RefinedRows.Row17340.word_checked RefinedRows.Row17340.checked RefinedRows.Row17340.margin.2

private theorem row17460 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 17460 17580 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row17460.geometry errors prefixError
    (hi:=17580) (picked:=RefinedRows.Row17460.picked) (price:=RefinedRows.Row17460.price)
    (roughWord:=445185319696) (marks:=427801889584)
    (refined_row_large (by decide : 13000 ≤ 17460) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row17460.rough_checked RefinedRows.Row17460.word_checked RefinedRows.Row17460.checked RefinedRows.Row17460.margin.2

theorem refined_errors_through_17580 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13000 17580 n) : HoldsAt n := by
  by_cases before17096 : (n+1)^128 ≤ 2^17096
  · exact refined_errors_through_17096 errors prefixError ⟨row.1,before17096⟩
  by_cases before17220 : (n+1)^128 ≤ 2^17220
  · exact row17096 errors prefixError ⟨(lt_of_not_ge before17096).le,before17220⟩
  by_cases before17340 : (n+1)^128 ≤ 2^17340
  · exact row17220 errors prefixError ⟨(lt_of_not_ge before17220).le,before17340⟩
  by_cases before17460 : (n+1)^128 ≤ 2^17460
  · exact row17340 errors prefixError ⟨(lt_of_not_ge before17340).le,before17460⟩
  exact row17460 errors prefixError ⟨(lt_of_not_ge before17460).le,row.2⟩

#print axioms refined_errors_through_17580

end OppermannP2.HalfJoint
