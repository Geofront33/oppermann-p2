import OppermannP2.Analytic.TailA10NoPsiCertificates
import OppermannP2.Analytic.TailA8NoPsiPackets
import OppermannP2.Analytic.TailA10Repriced

/-! Transfer the A10 slabs priced by the integrated Chebyshev estimate. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi

open Finset Real LegendreP2 ScoredSieve ScoredSieve.Design DyadicRosserSchedule
open Rosser Rosser.Groups Rosser.Groups.VectorWords
open ScoredSieve.Model (levels boundAt markOK maxOK maxOK_bound)
open private TailA10Upstream.encloses TailA10Upstream.cutoff_fits from OppermannP2.Analytic.TailA10Upstream
open scoped Nat

set_option maxHeartbeats 0
set_option maxRecDepth 8192

noncomputable section

private theorem normalized_le (rh : RiemannHypothesis) (htheta : DyadicPrimeMass.Theta4) {Z l r bound j : ℕ} {w : Words}
    (done_ : run Z=some w) (cap : Z≤8192) {b : Bool} (h : maxOK (w.side b) l r bound=true)
    (lower : l≤j) (upper : j≤r) (z : ℝ) :
    relative (atThreshold Z z) b j ≤ frac bound := by
  have hd := h
  simp only [maxOK,Bool.and_eq_true,decide_eq_true_eq] at hd
  have le := physical rh htheta done_ cap le_rfl (upper.trans_lt hd.1.2.1) b z
  have eq : state Z=w := by simp [state, done_]
  rw [eq] at le
  exact le.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (maxOK_bound h lower upper)) (Nat.cast_nonneg _))

theorem actualMain_of_certificate (rh : RiemannHypothesis) (htheta : DyadicPrimeMass.Theta4) {L : ℝ} (hL : 2490≤L) {lo hi : ℕ}
    (lower : lo≤TailEarlyRows.cutoffScore L) (upper : TailEarlyRows.cutoffScore L≤hi)
    (certificate : Certified lo hi) : 0.00605 < TailA10Upstream.actualMain L hi := by
  obtain ⟨w, minus, bounds, target, done_, total, marks⟩ := certificate
  simp only [repricedTotalsOK,Bool.and_eq_true,decide_eq_true_eq] at total
  obtain ⟨⟨cap, ok, eq, pass⟩, base⟩ := total
  have pass' : (0.00605:ℝ) < frac target := by
    have cast : (605:ℝ)*Q < 100000*(target:ℝ) := by exact_mod_cast pass
    exact (lt_div_iff₀ Q_pos).mpr (by linarith only [cast])
  apply TailA10Upstream.actualMain_of_window_bounds (floor:=0.00605) htheta hL lower upper ok eq (by norm_num) pass'
  · intro j l r
    exact normalized_le (b:=false) rh htheta done_ cap base l r _
  · intro k hk j l r
    exact normalized_le (b:=true) rh htheta done_ cap (List.all_eq_true.mp marks k (List.mem_range.mpr hk)) l r _

/-- The complete set of archived slab windows with the added six early scores. -/
structure AllSlabs : Prop where
  early : Certified 1782 1787
  rest : ∀ i < 240, Certified (Slabs.lo i) (Slabs.hi i)

theorem actualMain_from_slabs (rh : RiemannHypothesis) (htheta : DyadicPrimeMass.Theta4) (claims : AllSlabs) {L : ℝ} (hL : 2490≤L)
    (lower : 1782≤TailEarlyRows.cutoffScore L) (upper : TailEarlyRows.cutoffScore L≤6369) :
    ∃ cap, (exp ((31/250:ℝ)*L))^4≤(2:ℝ)^cap ∧ 0.00605<TailA10Upstream.actualMain L cap := by
  by_cases start : 1788≤TailEarlyRows.cutoffScore L
  · obtain ⟨i, index, lo, hi⟩ := Slabs.covers start upper
    exact ⟨Slabs.hi i, TailA10Upstream.cutoff_fits (TailA10Upstream.encloses (by linarith only [hL]) lo hi),
      actualMain_of_certificate rh htheta hL lo hi (claims.rest i index)⟩
  · have hi : TailEarlyRows.cutoffScore L≤1787 := by omega
    exact ⟨1787, TailA10Upstream.cutoff_fits (TailA10Upstream.encloses (by linarith only [hL]) lower hi),
      actualMain_of_certificate rh htheta hL lower hi claims.early⟩

theorem earlyMain_from_slab (rh : RiemannHypothesis) (htheta : DyadicPrimeMass.Theta4) (claim : Certified 1782 1787) {L : ℝ}
    (hL : 2490≤L) (lower : 1782≤TailEarlyRows.cutoffScore L) (upper : TailEarlyRows.cutoffScore L≤1787) :
    0.00605<TailA8Upstream.earlyMain L (TailA8Upstream.markedPrimes L) :=
  (TailA8Repriced.actualMain_eq_early hL lower upper) ▸ actualMain_of_certificate rh htheta hL lower upper claim

#print axioms actualMain_from_slabs
#print axioms earlyMain_from_slab

end

end OppermannP2.TailA8Repriced.NoFinitePsi
