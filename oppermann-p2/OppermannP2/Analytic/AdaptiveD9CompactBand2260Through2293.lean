import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.SharedFinish
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.SharedFinish

namespace OppermannP2

theorem compact_2260_through2293 {n : ℕ}
    (lo : 2^2260 ≤ (n^2+2*n)^4) (hi : (n^2+2*n)^4 < 2^2293) : HoldsAt n := by
  by_cases split : (n^2+2*n)^4 < 2^2276
  · exact AdaptiveD9CompactBand2260Through2276.verified lo split
  · exact AdaptiveD9CompactBand2276Through2293.verified (Nat.le_of_not_gt split) hi

#print axioms compact_2260_through2293

end OppermannP2
