import OppermannP2.Analytic.D9TerminalPairsBank926Wide

/-! The height-926 refund reads the leading rows of the common pair bank. -/

namespace OppermannP2.D9Terminal.H926Wide

open Finset FineD9 SievePointwise
open HalfTable (scale halfTableVolume)
open LegendreP2.DyadicPrimeMass (boundary)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private theorem pair_quote : 137241344981 ≤ ∑ i∈range 14, shortPairRow 374 926 3708 1826 139 i := by
  decide +kernel

theorem refund_read {n A J : ℕ} (large : 2^48≤n) (left : 1≤A)
    (height : (2:ℕ)^3704≤((n+1)^2-1)^4) (score : 3708≤J) :
    (137241344981:ℝ)*1826*halfTableVolume n 374≤(scale:ℝ)*
      ∑ m∈halfSupport n A (boundary 374),halfTent n A m*refund (J:ℝ) 1826 m := by
  apply shortPair_refund_read (h:=926) (J₀:=3708) (rows:=14) (cols:=139)
    large left (by decide) (by decide) (by decide) score (by decide) height (by decide) (by decide) _ pair_quote
  intro i hi j hj _
  unfold QuarterRectangle.address gridBox endScore offset
  dsimp only
  omega

#print axioms refund_read

end OppermannP2.D9Terminal.H926Wide
