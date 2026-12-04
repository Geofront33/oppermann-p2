import OppermannP2.InitialCertificate.PrimeBasis
import OppermannP2.InitialCertificate.FrontierThirdProduct

namespace OppermannP2.InitialCertificate.SegmentPrimes

open LegendreP2.CompletePrimes
open OppermannP2.InitialCertificate.Primorial (product)
open private thirdFactorProduct_dvd from OppermannP2.InitialCertificate.FrontierThirdProduct

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 9000000

private def bitmap : ℕ := basisBits% 12582912 12

private theorem bitmap_checked : basisSieve 12582912 12 = bitmap := by decide +kernel

private theorem bitmap_prime (i : ℕ) (hi : i < limit) :
    bitmap.testBit i = true ↔ (12582912 + i).Prime :=
  bitmap_checked ▸ basisSieve_prime (origin := 12582912) (k := 12) hi (by decide) (by decide)

checkBasisSegment% 12582912 12

noncomputable def fourthFactorProduct : ℕ := thirdFactorProduct * basisProductValue% 12582912

theorem fourthFactorProduct_dvd (p : ℕ) (hp : p.Prime) (bound : p < 2 ^ 24) :
    p ∣ fourthFactorProduct := by
  have identity : product 22 12582912 bitmap = basisProductValue% 12582912 :=
    basisProductIdentity% 12582912
  exact extend_basis (fun q hq hlo => thirdFactorProduct_dvd hq hlo) bitmap_prime identity hp bound

end OppermannP2.InitialCertificate.SegmentPrimes
