module

public import LegendreP2.FiniteCached
public import LegendreP2.CompletePrimeCounts

@[expose] public section

namespace LegendreP2.FiniteSieve

/-- The 854 numerical rows share the independently kernel-certified bitmap
of all 295947 primes below 2²². -/
def bitmapPass := cachedPass (CompletePrimes.primeList CompletePrimes.limit)

theorem bitmapPass_eq : bitmapPass = allPassed :=
  cachedPass_eq _ ((CompletePrimes.primeList_sorted _).imp (fun h => ne_of_lt h))
    (CompletePrimes.primeList_spec le_rfl)

set_option exponentiation.threshold 12000 in
theorem all_bands_of_bitmap {C : ℝ} (hd : Cutpoints.Dusart56 C) (checked : bitmapPass=true)
    {n : ℕ} (hlo : 2^4096≤(n+1)^128) (hhi : (n+1)^128≤2^10928) : InSquare n :=
  all_bands_of_check hd (bitmapPass_eq ▸ checked) hlo hhi

end LegendreP2.FiniteSieve
