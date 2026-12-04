module

public import LegendreP2.SimdBankTrace

@[expose] public section

namespace LegendreP2.FiniteSieve.SimdReciprocal
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

/-- Integer reciprocal sums from all prime bits below 2²². Their kernel
identity is proved independently in the bank certificate. -/
def allBins : List ReciprocalBin := bankWitness% 0,22

def bins (k : ℕ) := allBins.filter fun b => decide (128*k≤b.score)

theorem bins_eq (proof : fromBits 22 0 (slice 0 22)=allBins) (k : ℕ) :
    reciprocalBins (2^70) (2^k) (scoreList (CompletePrimes.primeList CompletePrimes.limit)) = bins k := by
  rw [at_cutoff _ _ (CompletePrimes.primeList_sorted _)]
  change List.filter _ (fromBits 22 0 (slice 0 22)) = _
  exact congrArg (List.filter _) proof

end LegendreP2.FiniteSieve.SimdReciprocal
