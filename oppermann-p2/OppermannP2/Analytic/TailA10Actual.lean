import OppermannP2.Analytic.TailEarlyReference
import OppermannP2.Analytic.TailA10Upstream

/-! The finite A10 model and the A6 discrepancy on the same actual hard window. -/

namespace OppermannP2.TailA10Actual

open Finset Real LegendreP2 ScoredSieve ScoredSieve.Design Rosser TailEarlyActual
open scoped Classical

noncomputable section

/-- The A10 archived main model uses exactly the ranks in the actual A6 sum. -/
theorem actualMain_eq (L : ℝ) (cap : ℕ) :
    TailA10Upstream.actualMain L cap = normalizedMainAt L cap := by
  have rank (p : ℕ) : ⌊height (log (p:ℝ)/L)*L/delta⌋₊ = upperRank L p := by
    unfold height delta upperRank
    norm_num only [NestedModel.G, NestedModel.beta, Rat.cast_div, Rat.cast_ofNat]
    congr 1
    congr 1
    congr 1
    congr 1
    ring
  let ss := atThreshold cap (zCut L)
  let V := density mass ss
  let band := Rosser.Groups.model ss
  change (112/125)*(band.lower (lowerRank L)/V) -
      (∑ p ∈ TailA8Upstream.markedPrimes L,
        TailA8Upstream.markCharge L p*(band.upper ⌊height (log (p:ℝ)/L)*L/delta⌋₊/V)) = _
  simp_rw [rank]
  rfl

private theorem half_mass {A X cap : ℕ} (theta : DyadicPrimeMass.Theta4)
    (ha : A < X) (half : (X:ℝ)/2 ≤ A)
    (length : (99/100:ℝ)*sqrt (X:ℝ) ≤ ((X-A:ℕ):ℝ))
    (height : 2490 ≤ log (X:ℝ)) (fits : (zCut (log (X:ℝ)))^4 ≤ (2:ℝ)^cap)
    (main : 0.00605 < normalizedMainAt (log (X:ℝ)) cap) :
    let z := zCut (log (X:ℝ))
    let S := TailModel.hardSupport A X z
    0.000001 < (∑ m∈S,TailModel.hardWeight X m)/((X-A:ℕ):ℝ)/Volume.sieveVolume z := by
  let L := log (X:ℝ)
  let z := zCut L
  let V := Volume.sieveVolume z
  let H : ℝ := ((X-A:ℕ):ℝ)
  have Hp : 0 < H := Nat.cast_pos.mpr (Nat.sub_pos_of_lt ha)
  have Vp : 0 < V := Volume.sieveVolume_pos z
  have xn : (0:ℝ) ≤ X := Nat.cast_nonneg X
  have Aup : (A:ℝ) ≤ 2*X := (Nat.cast_le.mpr ha.le).trans (by linarith only [xn])
  have Xgood : (X:ℝ)/2 ≤ X ∧ (X:ℝ) ≤ 2*X := by constructor <;> linarith only [xn]
  have analytic := TailEarlyA6.A6_at_cap theta ⟨half,Aup⟩ Xgood height fits
  have error : |signedFloorAt A X X cap/H/V| ≤ (100/99)*0.00598 := by
    rw [abs_div,abs_div,abs_of_pos Hp,abs_of_pos Vp, div_le_iff₀ Vp,div_le_iff₀ Hp]
    apply analytic.trans
    have one := mul_le_mul_of_nonneg_left (TailEnvelope.envelope_lt height).le
      (mul_nonneg (sqrt_nonneg (X:ℝ)) Vp.le)
    have two := mul_le_mul_of_nonneg_right length
      (show 0 ≤ (100/99:ℝ)*0.00598*V by positivity)
    nlinarith only [one,two]
  have bound := normalized_at_cap ha (by linarith only [height]) fits
  have lower : (0.000001:ℝ) < normalizedMainAt L cap + signedFloorAt A X X cap/H/V := by
    have errorLower := (abs_le.mp error).1
    linarith only [main,errorLower]
  exact lower.trans_le bound

/-- The numerical A10 rows and the six early rows apply to the actual
halves independently, including at a score boundary between them. -/
theorem holdsAt_of_rows {n : ℕ} (hn : 199 ≤ n)
    (theta : DyadicPrimeMass.Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    (height : ∀ r, 2490 ≤ log ((TailModel.ends n r).2:ℝ))
    (upper : ∀ r, log ((TailModel.ends n r).2:ℝ) ≤ 8900)
    (rows : ∀ L : ℝ, 2490 ≤ L → 1788 ≤ TailEarlyRows.cutoffScore L →
      TailEarlyRows.cutoffScore L ≤ 6369 →
      ∃ cap, (zCut L)^4 ≤ (2:ℝ)^cap ∧ 0.0063 < TailA10Upstream.actualMain L cap) : HoldsAt n := by
  let V (r : Bool) := Volume.sieveVolume (zCut (log ((TailModel.ends n r).2:ℝ)))
  apply TailModel.holdsAt_of_normalized_hardWeight hn V height
    (fun r => ExplicitPrimeEstimates.tail_density theta (height r))
  intro r
  let A := (TailModel.ends n r).1
  let X := (TailModel.ends n r).2
  let L := log (X:ℝ)
  have geo := TailModel.half_geometry hn r
  have scores := TailEarlyRows.score_bounds (height r) (upper r)
  by_cases early : TailEarlyRows.cutoffScore L ≤ 1787
  · exact early_mass_of_A6 geo.1 (height r) early geo.2.2.le
      (TailA8Upstream.earlyActualMain_floor (TailA8Upstream.butheA8_of_thetaRoot root)
        theta (height r) scores.1 early)
      (TailEarlyA6.early_A6 theta geo.1.le geo.2.1 (height r) early)
  · have lower : 1788 ≤ TailEarlyRows.cutoffScore L := by omega
    obtain ⟨cap,fits,main⟩ := rows L (height r) lower scores.2
    rw [actualMain_eq] at main
    exact half_mass theta geo.1 geo.2.1 geo.2.2.le (height r) fits
      ((by norm_num : (0.00605:ℝ) < 0.0063).trans main)

set_option maxRecDepth 4096 in
/-- The near-target reference certificate and the finite A10 model are
continuous in `n` up to the endpoint height 8900. -/
theorem connected_of_rows {n : ℕ} (theta : DyadicPrimeMass.Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    (low : 4952*10^537 ≤ n) (upper : ∀ r, log ((TailModel.ends n r).2:ℝ) ≤ 8900)
    (rows : ∀ L : ℝ, 2490 ≤ L → 1788 ≤ TailEarlyRows.cutoffScore L →
      TailEarlyRows.cutoffScore L ≤ 6369 →
      ∃ cap, (zCut L)^4 ≤ (2:ℝ)^cap ∧ 0.0063 < TailA10Upstream.actualMain L cap) : HoldsAt n := by
  by_cases small : n < 10^542
  · exact TailEarlyReference.connected_band theta root low small
  · have middle : (5*10^540:ℕ) ≤ 10^542 := by
      rw [show (10:ℕ)^542 = 10^2*10^540 from (pow_add 10 2 540).symm]
      exact Nat.mul_le_mul_right (10^540) (by decide : 5 ≤ 10^2)
    have start : 5*10^540 ≤ n := middle.trans (Nat.le_of_not_gt small)
    have exp : (10:ℕ)^2 ≤ 10^540 := Nat.pow_le_pow_right (by decide) (by decide)
    have hn : (199:ℕ) ≤ n :=
      ((by decide : (199:ℕ) ≤ 5*10^2).trans (Nat.mul_le_mul_left 5 exp)).trans start
    exact holdsAt_of_rows hn theta root (TailModel.tail_log_cutoff start) upper rows

private theorem log_cap : log (((4:ℝ)*10^1932)^2) ≤ 8900 := by
  rw [log_pow, log_mul (by norm_num) (by positivity), log_pow,
    show (4:ℝ) = 2^2 by norm_num, log_pow, log_ten_eq]
  norm_num only [Nat.cast_ofNat]
  linarith only [log_two_lt_d9,log_five_lt_d9]

set_option maxRecDepth 8192 in
private theorem endpoint_cap {n : ℕ} (hn : 199 ≤ n) (hi : n < 4*10^1932) (r : Bool) :
    log ((TailModel.ends n r).2:ℝ) ≤ 8900 := by
  have geo := TailModel.half_geometry hn r
  have pos : (0:ℝ) < ((TailModel.ends n r).2:ℝ) :=
    Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt geo.1)
  have hb : (TailModel.ends n r).2 ≤ (n+1)^2 := by
    have lp : n*(n+1) = n^2+n := by ring
    have rp : (n+1)^2 = n^2+2*n+1 := by ring
    cases r <;> simp only [TailModel.ends,lp,rp,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have xup : ((TailModel.ends n r).2:ℝ) ≤ (((n+1:ℕ):ℝ)^2) := by exact_mod_cast hb
  have nup : ((n+1:ℕ):ℝ) ≤ (4:ℝ)*10^1932 := by exact_mod_cast Nat.succ_le_of_lt hi
  exact (log_le_log pos (xup.trans (pow_le_pow_left₀ (by positivity) nup 2))).trans log_cap

set_option maxRecDepth 8192 in
/-- A concrete interval spanning the reference band and the full A10 table. -/
theorem explicit_of_rows {n : ℕ} (theta : DyadicPrimeMass.Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    (low : 4952*10^537 ≤ n) (high : n < 4*10^1932)
    (rows : ∀ L : ℝ, 2490 ≤ L → 1788 ≤ TailEarlyRows.cutoffScore L →
      TailEarlyRows.cutoffScore L ≤ 6369 →
      ∃ cap, (zCut L)^4 ≤ (2:ℝ)^cap ∧ 0.0063 < TailA10Upstream.actualMain L cap) : HoldsAt n := by
  have scale : (1:ℕ) ≤ 10^537 := Nat.one_le_pow 537 10 (by decide)
  have hn : 199 ≤ n := calc
    _ ≤ 4952*1 := by decide
    _ ≤ 4952*10^537 := Nat.mul_le_mul_left 4952 scale
    _ ≤ n := low
  exact connected_of_rows theta root low (endpoint_cap hn high) rows

end
end OppermannP2.TailA10Actual
