import D9Bridge800To1000
import D9Count988
import FiniteThrough800

namespace OppermannP2.FourRegimeVerified988

set_option exponentiation.threshold 45000

theorem holdsAt_from_800 {n : ℕ} (lower : 2^800 ≤ n^2+2*n) : HoldsAt n := by
  have score := Nat.pow_le_pow_left lower 4
  rw [← pow_mul] at score
  exact D9VerifiedScore.covered_to_unbounded D9Bridge800To1000.covered800To1000
    (by decide : 4*988 ≤ 4*1000) D9Count988.holdsAt score

theorem oppermann_p2 : Target := FiniteThrough800.join holdsAt_from_800

#print axioms oppermann_p2

end OppermannP2.FourRegimeVerified988
