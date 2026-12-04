import OppermannP2.HalfJointRefinedErrorsThrough15176
import OppermannP2.HalfJointRefinedRow13640
import OppermannP2.HalfJointRefinedRow13768
import OppermannP2.HalfJointRefinedRow13896
import OppermannP2.HalfJointRefinedRow14024
import OppermannP2.HalfJointRefinedRow14152
import OppermannP2.HalfJointRefinedRow14280
import OppermannP2.HalfJointRefinedRow14408
import OppermannP2.HalfJointRefinedRow14536
import OppermannP2.HalfJointRefinedRow14664
import OppermannP2.HalfJointRefinedRow14792
import OppermannP2.HalfJointRefinedRow14920
import OppermannP2.HalfJointRefinedRow15048
import OppermannP2.HalfJointRefinedRow15176
import OppermannP2.HalfJointRefinedRow15304
import OppermannP2.HalfJointRefinedRow15432
import OppermannP2.HalfJointRefinedRow15560

namespace OppermannP2.HalfJoint

open FirstClamped.Refined (GroupErrorBound)
open HalfGreaves (MarkPrefixBound)

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 24000


private theorem row15176 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 15176 15304 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row15176.geometry errors prefixError
    (hi:=15304) (picked:=RefinedRows.Row15176.picked) (price:=RefinedRows.Row15176.price)
    (roughWord:=445185170936) (marks:=424515938753)
    (refined_row_large (by decide : 13000 ≤ 15176) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row15176.rough_checked RefinedRows.Row15176.word_checked RefinedRows.Row15176.checked RefinedRows.Row15176.margin.2

private theorem row15304 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 15304 15432 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row15304.geometry errors prefixError
    (hi:=15432) (picked:=RefinedRows.Row15304.picked) (price:=RefinedRows.Row15304.price)
    (roughWord:=445185199457) (marks:=424740468483)
    (refined_row_large (by decide : 13000 ≤ 15304) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row15304.rough_checked RefinedRows.Row15304.word_checked RefinedRows.Row15304.checked RefinedRows.Row15304.margin.2

private theorem row15432 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 15432 15560 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row15432.geometry errors prefixError
    (hi:=15560) (picked:=RefinedRows.Row15432.picked) (price:=RefinedRows.Row15432.price)
    (roughWord:=445185222697) (marks:=424958314882)
    (refined_row_large (by decide : 13000 ≤ 15432) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row15432.rough_checked RefinedRows.Row15432.word_checked RefinedRows.Row15432.checked RefinedRows.Row15432.margin.2

private theorem row15560 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 15560 15688 n) : HoldsAt n :=
  RefinedFamily.holdsAt_of_prices_of_errors RefinedRows.Row15560.geometry errors prefixError
    (hi:=15688) (picked:=RefinedRows.Row15560.picked) (price:=RefinedRows.Row15560.price)
    (roughWord:=445185241627) (marks:=425178918740)
    (refined_row_large (by decide : 13000 ≤ 15560) row.1)
    (by decide) (by decide) (by decide) row
    RefinedRows.Row15560.rough_checked RefinedRows.Row15560.word_checked RefinedRows.Row15560.checked RefinedRows.Row15560.margin.2

theorem refined_errors_through_15688 (errors : GroupErrorBound) (prefixError : MarkPrefixBound) {n : ℕ}
    (row : InFiniteScore 13000 15688 n) : HoldsAt n := by
  by_cases before15176 : (n+1)^128 ≤ 2^15176
  · exact refined_errors_through_15176 errors prefixError ⟨row.1,before15176⟩
  by_cases before15304 : (n+1)^128 ≤ 2^15304
  · exact row15176 errors prefixError ⟨(lt_of_not_ge before15176).le,before15304⟩
  by_cases before15432 : (n+1)^128 ≤ 2^15432
  · exact row15304 errors prefixError ⟨(lt_of_not_ge before15304).le,before15432⟩
  by_cases before15560 : (n+1)^128 ≤ 2^15560
  · exact row15432 errors prefixError ⟨(lt_of_not_ge before15432).le,before15560⟩
  exact row15560 errors prefixError ⟨(lt_of_not_ge before15560).le,row.2⟩

#print axioms refined_errors_through_15688

end OppermannP2.HalfJoint
