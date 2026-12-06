import OppermannP2.Analytic.D8Pilot1968Numbers
import OppermannP2.Analytic.D8Pilot1968Marker

namespace OppermannP2.D8Pilot1968

theorem verified {n : ℕ} (lo : 2^1968 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^1972) : HoldsAt n :=
  holdsAt_of_checks fastPower fastPower_sound numeric marker_check lo hi

#print axioms verified

end OppermannP2.D8Pilot1968
