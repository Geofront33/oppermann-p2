import OppermannP2.Analytic.D9VerifiedScoreCover
import OppermannP2.Analytic.AdaptiveD9Separated2293Through2325.Verified
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.Verified
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.Verified
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.Verified

namespace OppermannP2.AdaptiveD9Shared2293Through2354

theorem verified {n : ℕ} (lo : 2^2293 ≤ (n^2+2*n)^4)
    (hi : (n^2+2*n)^4 < 2^2354) : HoldsAt n :=
  D9VerifiedScore.covered
    [⟨2293,2325,AdaptiveD9Separated2293Through2325.verified⟩,
     ⟨2325,2335,AdaptiveD9SharedMark2325Through2335.verified⟩,
     ⟨2335,2347,AdaptiveD9SharedMark2335Through2347.verified⟩,
     ⟨2347,2354,AdaptiveD9SharedMark2347Through2354.verified⟩]
    (by decide) lo hi

def intervalStart : ℕ := 191744319729521386533742683410618855052250334419808316564904639894177349867271690925151
def intervalStop : ℕ := 37850901196460709132132706881483558694803293265430560087659267731750695368993869026928284

set_option exponentiation.threshold 10000000 in
theorem holdsAt_interval {n : ℕ} (lo : intervalStart ≤ n) (hi : n < intervalStop) : HoldsAt n := by
  have monotone {x y : ℕ} (order : x ≤ y) : (x^2+2*x)^4 ≤ (y^2+2*y)^4 :=
    Nat.pow_le_pow_left (Nat.add_le_add (Nat.pow_le_pow_left order 2) (Nat.mul_le_mul_left 2 order)) 4
  have first : 2^2293 ≤ (intervalStart^2+2*intervalStart)^4 := by decide +kernel
  have last : ((intervalStop-1)^2+2*(intervalStop-1))^4 < 2^2354 := by decide +kernel
  have before : n ≤ intervalStop-1 := by omega
  exact verified (first.trans (monotone lo)) ((monotone before).trans_lt last)

#print axioms verified
#print axioms holdsAt_interval

end OppermannP2.AdaptiveD9Shared2293Through2354
