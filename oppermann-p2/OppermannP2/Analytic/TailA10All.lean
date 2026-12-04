import A10Certificates.AllRows
import OppermannP2.Analytic.TailA10Upstream

/-!
The numeric dependencies of this optional module are generated and
kernel-checked by `lake env python3 check_a10_slabs.py`.
-/

namespace OppermannP2.TailA10Upstream

/-- The published A10 table bounds the actual half-interval model on all
remaining finite tail scores. -/
theorem actualMain_full
    (buthe : TailA8Sound.ButheA8) (theta : LegendreP2.DyadicPrimeMass.Theta4)
    {L : ℝ} (hL : 2490 ≤ L) (lower : 1788 ≤ TailEarlyRows.cutoffScore L)
    (upper : TailEarlyRows.cutoffScore L ≤ 6369) :
    ∃ cap, (Real.exp ((31/250:ℝ)*L))^4 ≤ (2:ℝ)^cap ∧ 0.0063 < actualMain L cap :=
  actualMain_from_slabs buthe theta A10Certificates.all_rows hL lower upper

#print axioms actualMain_full

end OppermannP2.TailA10Upstream
