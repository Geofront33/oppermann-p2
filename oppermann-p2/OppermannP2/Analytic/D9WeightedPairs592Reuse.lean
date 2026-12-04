import OppermannP2.Analytic.D9WeightedRefund590Reuse

namespace OppermannP2.D9Terminal.H592Reuse

open Finset LegendreP2 SievePointwise
open HalfTable (scale halfTableVolume)
open DyadicPrimeMass (boundary)

theorem refund2360 {n A J : ℕ} (large : 2^48≤n) (one : 1≤A) (side : A=n^2 ∨ A=n*(n+1))
    (height : 2^2360≤((n+1)^2-1)^4) (past : 2365≤J) :
    (76795749935:ℝ)*1157*halfTableVolume n 256 ≤
      (scale:ℝ)*∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund J 1157 m := by
  have here := H590Analytic.refund2360_reuse (Y:=1157) large one side height (by omega : 2361+1157≤J+1153)
  simpa only [show 77062170577*1153/1157 = (76795749935:ℕ) by decide,Nat.cast_ofNat] using here

end OppermannP2.D9Terminal.H592Reuse
