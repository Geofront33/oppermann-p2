import OppermannP2.HalfJointRefinedErrorsThrough21888
import OppermannP2.HalfJointRefinedRows19952To20256
import OppermannP2.HalfJointRefinedRows20256To20536
import OppermannP2.HalfJointRefinedRows20536To20788
import OppermannP2.HalfJointRefinedRows20788To21020
import OppermannP2.HalfJointRefinedRows21020To21232
import OppermannP2.HalfJointRefinedRows21232To21420
import OppermannP2.HalfJointRefinedRows21420To21592
import OppermannP2.HalfJointRefinedRows21592To21748
import OppermannP2.HalfJointRefinedRows21748To21888
import OppermannP2.HalfJointRefinedRows21888To22016

namespace OppermannP2.HalfJoint

open FirstClamped.Refined (GroupErrorBound)
open HalfGreaves (MarkPrefixBound)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 24000


private theorem row21888 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 21888 21920 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row21888.geometry errors prefixError
    (hi:=21920) (picked:=RefinedRows.Row21888.picked) (price:=RefinedRows.Row21888.price)
    (roughWord:=445185323076) (marks:=431255908183)
    (refined_row_large (by decide : 13000 ≤ 21888) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row21888.rough_checked RefinedRows.Row21888.word_checked RefinedRows.Row21888.checked RefinedRows.Row21888.margin.2

private theorem row21920 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 21920 21952 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row21920.geometry errors prefixError
    (hi:=21952) (picked:=RefinedRows.Row21920.picked) (price:=RefinedRows.Row21920.price)
    (roughWord:=445185323076) (marks:=431295035791)
    (refined_row_large (by decide : 13000 ≤ 21920) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row21920.rough_checked RefinedRows.Row21920.word_checked RefinedRows.Row21920.checked RefinedRows.Row21920.margin.2

private theorem row21952 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 21952 21984 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row21952.geometry errors prefixError
    (hi:=21984) (picked:=RefinedRows.Row21952.picked) (price:=RefinedRows.Row21952.price)
    (roughWord:=445185323076) (marks:=431334258276)
    (refined_row_large (by decide : 13000 ≤ 21952) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row21952.rough_checked RefinedRows.Row21952.word_checked RefinedRows.Row21952.checked RefinedRows.Row21952.margin.2

private theorem row21984 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 21984 22016 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row21984.geometry errors prefixError
    (hi:=22016) (picked:=RefinedRows.Row21984.picked) (price:=RefinedRows.Row21984.price)
    (roughWord:=445185323076) (marks:=431373065189)
    (refined_row_large (by decide : 13000 ≤ 21984) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row21984.rough_checked RefinedRows.Row21984.word_checked RefinedRows.Row21984.checked RefinedRows.Row21984.margin.2

theorem refined_errors_through_22016 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13000 22016 n) : HoldsAt n := by
  by_cases before21888 : (n+1)^128 ≤ 2^21888
  · exact refined_errors_through_21888 errors prefixError ⟨row.1,before21888⟩
  by_cases before21920 : (n+1)^128 ≤ 2^21920
  · exact row21888 errors prefixError ⟨(lt_of_not_ge before21888).le,before21920⟩
  by_cases before21952 : (n+1)^128 ≤ 2^21952
  · exact row21920 errors prefixError ⟨(lt_of_not_ge before21920).le,before21952⟩
  by_cases before21984 : (n+1)^128 ≤ 2^21984
  · exact row21952 errors prefixError ⟨(lt_of_not_ge before21952).le,before21984⟩
  exact row21984 errors prefixError ⟨(lt_of_not_ge before21984).le,row.2⟩

#print axioms refined_errors_through_22016

end OppermannP2.HalfJoint
