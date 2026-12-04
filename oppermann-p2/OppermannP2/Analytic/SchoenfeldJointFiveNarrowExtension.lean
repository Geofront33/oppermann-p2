import OppermannP2.Analytic.SchoenfeldJointFiveWideCore
import FiveSharedRows146To441

/-! Extend the continuous range using the width-four shared-stage and shared-middle checks. -/

namespace OppermannP2.HalfJoint

set_option Elab.async false
set_option exponentiation.threshold 35000

theorem initial_through29504 {n : ℕ} (start : 2 ≤ n)
    (stop : (n+1)^128 ≤ 2^29504) : HoldsAt n := by
  by_cases early : (n+1)^128 ≤ 2^28320
  · exact initial_through28320 start early
  exact FiveSharedRows146To441.holdsAt ⟨(lt_of_not_ge early).le,stop⟩

/-- Every smaller closed score bound follows from the same width-four certificate. -/
theorem initial_at_score {score n : ℕ} (bound : score ≤ 29504) (start : 2 ≤ n)
    (stop : (n+1)^128 ≤ 2^score) : HoldsAt n :=
  initial_through29504 start (stop.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) bound))

theorem initial_through28416 {n : ℕ} (start : 2 ≤ n)
    (stop : (n+1)^128 ≤ 2^28416) : HoldsAt n :=
  initial_at_score (by decide) start stop

theorem initial_through28512 {n : ℕ} (start : 2 ≤ n)
    (stop : (n+1)^128 ≤ 2^28512) : HoldsAt n :=
  initial_at_score (by decide) start stop

theorem initial_through28608 {n : ℕ} (start : 2 ≤ n)
    (stop : (n+1)^128 ≤ 2^28608) : HoldsAt n :=
  initial_at_score (by decide) start stop

theorem initial_through28704 {n : ℕ} (start : 2 ≤ n)
    (stop : (n+1)^128 ≤ 2^28704) : HoldsAt n :=
  initial_at_score (by decide) start stop

theorem initial_through28800 {n : ℕ} (start : 2 ≤ n)
    (stop : (n+1)^128 ≤ 2^28800) : HoldsAt n :=
  initial_at_score (by decide) start stop

theorem initial_through28896 {n : ℕ} (start : 2 ≤ n)
    (stop : (n+1)^128 ≤ 2^28896) : HoldsAt n :=
  initial_at_score (by decide) start stop

theorem initial_through28992 {n : ℕ} (start : 2 ≤ n)
    (stop : (n+1)^128 ≤ 2^28992) : HoldsAt n :=
  initial_at_score (by decide) start stop

#print axioms initial_through28416
#print axioms initial_through28512
#print axioms initial_through28608
#print axioms initial_through28704
#print axioms initial_through28800
#print axioms initial_through28896
#print axioms initial_through28992
#print axioms initial_through29504

end OppermannP2.HalfJoint
