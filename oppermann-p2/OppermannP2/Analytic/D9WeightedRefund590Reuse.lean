import OppermannP2.Analytic.D9WeightedPairs590Analytic

/-! Reuse the checked score-2360 refund when the trim changes. -/

namespace OppermannP2.D9Terminal.H590Analytic

open Finset LegendreP2 SievePointwise
open HalfTable (scale halfTableVolume)
open DyadicPrimeMass (boundary)

theorem refund2360_reuse {n A J Y : ℕ} (large : 2^48≤n) (one : 1≤A)
    (side : A=n^2 ∨ A=n*(n+1)) (height : 2^2360≤((n+1)^2-1)^4)
    (gap : 2361+Y ≤ J+1153) :
    ((77062170577*1153/Y:ℕ):ℝ)*Y*halfTableVolume n 256 ≤
      (scale:ℝ)*∑ m∈halfSupport n A (boundary 256),halfTent n A m*refund J Y m := by
  have castGap : (2361:ℝ)+(Y:ℝ) ≤ (J:ℝ)+1153 := by exact_mod_cast gap
  have prior := refund2360 (J:=2361) large one side height le_rfl
  exact analyticRefund_reuse (F:=77062170577) (J₀:=2361) (Y₀:=1153) (Y:=Y)
    (by simp only [Nat.cast_ofNat]; linarith only [castGap])
    (by simpa only [Nat.cast_ofNat] using prior)

#print axioms refund2360_reuse

end OppermannP2.D9Terminal.H590Analytic
