import OppermannP2.Analytic.D9WeightedRefund590Reuse

namespace OppermannP2.D9Terminal.H591HalfReuse

open Finset LegendreP2 SievePointwise
open HalfTable (scale halfTableVolume)
open DyadicPrimeMass (boundary)

theorem refund2360 {n A J : ℕ} (large : 2^48≤n) (one : 1≤A) (side : A=n^2 ∨ A=n*(n+1))
    (height : 2^2360≤((n+1)^2-1)^4) (past : 2364≤J) :
    (76862182245:ℝ)*1156*halfTableVolume n 256 ≤
      (scale:ℝ)*∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund J 1156 m := by
  have here := H590Analytic.refund2360_reuse (Y:=1156) large one side height (by omega : 2361+1156≤J+1153)
  simpa only [show 77062170577*1153/1156 = (76862182245:ℕ) by decide,Nat.cast_ofNat] using here

end OppermannP2.D9Terminal.H591HalfReuse
