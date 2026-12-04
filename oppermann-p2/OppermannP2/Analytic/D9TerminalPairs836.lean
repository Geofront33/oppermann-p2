import OppermannP2.Analytic.D9TerminalPairsSmallBank829

/-! The height-836 refund reads the first ten rows of the common pair bank. -/

namespace OppermannP2.D9Terminal.H836

open Finset FineD9 SievePointwise
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)
open H829 (shortPairRow shortPair_refund_read)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

private theorem pair_quote : 132747013381 ≤ ∑ i∈range 10, shortPairRow 339 836 3348 1642 125 i := by
  decide +kernel

theorem refund_read {n A J : ℕ} (large : 2^48≤n) (left : 1≤A)
    (height : (2:ℕ)^3344≤((n+1)^2-1)^4) (score : 3348≤J) :
    (132747013381:ℝ)*1642*halfTableVolume n 339≤(scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 339),halfTent n A m*refund (J:ℝ) 1642 m := by
  apply shortPair_refund_read (h:=836) (J₀:=3348) (rows:=10) (cols:=125)
    large left (by decide) (by decide) (by decide) score (by decide) height (by decide) (by decide) _ pair_quote
  intro i hi j hj _
  unfold QuarterRectangle.address gridBox endScore offset
  dsimp only
  omega

#print axioms refund_read

end OppermannP2.D9Terminal.H836
