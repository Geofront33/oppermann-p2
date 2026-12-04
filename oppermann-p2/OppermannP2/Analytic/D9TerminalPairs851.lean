import OppermannP2.Analytic.D9TerminalPairsSmallBank829

/-! The height-851 refund reads the first eleven rows of the common pair bank. -/

namespace OppermannP2.D9Terminal.H851

open Finset FineD9 SievePointwise
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open H829 (shortPairRow shortPair_refund_read)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private theorem pair_quote : 152374242008 ≤ ∑ i∈range 11, shortPairRow 341 851 3408 1673 128 i := by
  decide +kernel

theorem refund_read {n A J : ℕ} (large : 2^48≤n) (left : 1≤A)
    (height : (2:ℕ)^3404≤((n+1)^2-1)^4) (score : 3408≤J) :
    (152374242008:ℝ)*1673*halfTableVolume n 341≤(scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 341),halfTent n A m*refund (J:ℝ) 1673 m := by
  apply shortPair_refund_read (h:=851) (J₀:=3408) (rows:=11) (cols:=128)
    large left (by decide) (by decide) (by decide) score (by decide) height (by decide) (by decide) _ pair_quote
  intro i hi j hj _
  unfold QuarterRectangle.address gridBox endScore offset
  dsimp only
  omega

#print axioms refund_read

end OppermannP2.D9Terminal.H851
