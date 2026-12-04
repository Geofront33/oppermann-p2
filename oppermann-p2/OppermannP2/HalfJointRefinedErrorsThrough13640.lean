import OppermannP2.HalfJointRefinedFamilyErrorInputs
import OppermannP2.HalfJointFirstRefinedErrorInputs
import OppermannP2.HalfJointSecondRefinedVerified
import OppermannP2.HalfJointThirdRefinedVerified
import OppermannP2.HalfJointFourthRefinedVerified
import OppermannP2.HalfJointFifthRefinedVerified

namespace OppermannP2.HalfJoint

open FirstClamped.Refined (GroupErrorBound)
open HalfGreaves (MarkPrefixBound)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 24000

theorem refined_row_large {lo n : ℕ} (fit : 13000 ≤ lo)
    (threshold : 2^lo ≤ (n+1)^128) : 511 ≤ n := by
  by_contra! small
  have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
  have base : (512:ℕ)^128 < 2^13000 := by decide +kernel
  exact (base.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) fit)).not_ge (threshold.trans cap)

private theorem row13000 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13000 13128 n) : HoldsAt n :=
  FirstClamped.Refined.certified_of_errors errors prefixError row

private theorem row13128 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13128 13256 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors SecondRefined.geometry errors prefixError
    (hi:=13256) (picked:=SecondRefined.picked) (price:=SecondRefined.price)
    (roughWord:=445181482100) (marks:=420730081589)
    (refined_row_large (by decide : 13000 ≤ 13128) row.1)
    (by decide) (by decide) (by decide) row
    SecondRefined.rough_checked SecondRefined.word_checked SecondRefined.checked SecondRefined.margin.2

private theorem row13256 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13256 13384 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors ThirdRefined.geometry errors prefixError
    (hi:=13384) (picked:=ThirdRefined.picked) (price:=ThirdRefined.price)
    (roughWord:=445182167631) (marks:=420980356063)
    (refined_row_large (by decide : 13000 ≤ 13256) row.1)
    (by decide) (by decide) (by decide) row
    ThirdRefined.rough_checked ThirdRefined.word_checked ThirdRefined.checked ThirdRefined.margin.2

private theorem row13384 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13384 13512 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors FourthRefined.geometry errors prefixError
    (hi:=13512) (picked:=FourthRefined.picked) (price:=FourthRefined.price)
    (roughWord:=445182732926) (marks:=421223531842)
    (refined_row_large (by decide : 13000 ≤ 13384) row.1)
    (by decide) (by decide) (by decide) row
    FourthRefined.rough_checked FourthRefined.word_checked FourthRefined.checked FourthRefined.margin.2

private theorem row13512 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13512 13640 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors FifthRefined.geometry errors prefixError
    (hi:=13640) (picked:=FifthRefined.picked) (price:=FifthRefined.price)
    (roughWord:=445183198598) (marks:=421471494138)
    (refined_row_large (by decide : 13000 ≤ 13512) row.1)
    (by decide) (by decide) (by decide) row
    FifthRefined.rough_checked FifthRefined.word_checked FifthRefined.checked FifthRefined.margin.2

theorem refined_errors_through_13640 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13000 13640 n) : HoldsAt n := by
  by_cases before13128 : (n+1)^128 ≤ 2^13128
  · exact row13000 errors prefixError ⟨row.1,before13128⟩
  by_cases before13256 : (n+1)^128 ≤ 2^13256
  · exact row13128 errors prefixError ⟨(lt_of_not_ge before13128).le,before13256⟩
  by_cases before13384 : (n+1)^128 ≤ 2^13384
  · exact row13256 errors prefixError ⟨(lt_of_not_ge before13256).le,before13384⟩
  by_cases before13512 : (n+1)^128 ≤ 2^13512
  · exact row13384 errors prefixError ⟨(lt_of_not_ge before13384).le,before13512⟩
  exact row13512 errors prefixError ⟨(lt_of_not_ge before13512).le,row.2⟩

#print axioms refined_errors_through_13640

end OppermannP2.HalfJoint
