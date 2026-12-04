import OppermannP2.Analytic.D9TerminalPairsBank861

/-! The height-861 refund reads the first eleven rows of the common pair bank. -/

namespace OppermannP2.D9Terminal.H861

open Finset FineD9 SievePointwise
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private theorem pair_quote : 173060266083 ≤ ∑ i∈range 11, shortPairRow 341 861 3448 1694 131 i := by
  decide +kernel

theorem refund_read {n A J : ℕ} (large : 2^48≤n) (left : 1≤A)
    (height : (2:ℕ)^3444≤((n+1)^2-1)^4) (score : 3448≤J) :
    (173060266083:ℝ)*1694*halfTableVolume n 341≤(scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 341),halfTent n A m*refund (J:ℝ) 1694 m := by
  apply shortPair_refund_read (h:=861) (J₀:=3448) (rows:=11) (cols:=131)
    large left (by decide) (by decide) (by decide) score (by decide) height (by decide) (by decide) _ pair_quote
  intro i hi j hj _
  unfold QuarterRectangle.address gridBox endScore offset
  dsimp only
  omega

#print axioms refund_read

end OppermannP2.D9Terminal.H861
