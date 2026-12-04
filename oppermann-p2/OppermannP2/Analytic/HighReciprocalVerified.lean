import OppermannP2.Analytic.ReciprocalVerifiedCore
import OppermannP2.Analytic.HighUnboundedSplice
import NoPsiA8Replay.AllSlabs

/-! The unbounded half-interval tail from the checked reciprocal cut. -/

namespace OppermannP2

set_option exponentiation.threshold 24000

theorem high_3589_unbounded {n : ℕ} (lo : Nat.sqrt (2^3589) ≤ n) : HoldsAt n :=
  high_3589_of_compact_reciprocals TailA8Repriced.NoFinitePsi.allSlabs
    verified_compact_reciprocal_splices.1 verified_compact_reciprocal_splices.2.1 lo

#print axioms high_3589_unbounded

end OppermannP2
