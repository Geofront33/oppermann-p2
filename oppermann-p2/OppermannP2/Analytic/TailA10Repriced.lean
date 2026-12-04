import OppermannP2.Analytic.TailA10RepricedCertificates
import OppermannP2.Analytic.TailA8RepricedSound
import OppermannP2.Analytic.TailA10Upstream

/-! Transfer repriced A10 integer slabs to the actual hard-window model. -/

namespace OppermannP2.TailA8Repriced

open Finset Real LegendreP2 ScoredSieve ScoredSieve.Design DyadicRosserSchedule
open Rosser Rosser.Groups Rosser.Groups.VectorWords
open ScoredSieve.Model (levels boundAt markOK maxOK maxOK_bound)
open private TailA10Upstream.encloses TailA10Upstream.cutoff_fits from OppermannP2.Analytic.TailA10Upstream
open scoped Nat

set_option maxHeartbeats 0
set_option maxRecDepth 8192

noncomputable section

private theorem normalized_le (rh : RiemannHypothesis) (early : EarlyTheta)
    (htheta : DyadicPrimeMass.Theta4) {Z l r bound j : ℕ} {w : Words}
    (done_ : run Z=some w) (cap : Z≤8192) {b : Bool} (h : maxOK (w.side b) l r bound=true)
    (lower : l≤j) (upper : j≤r) (z : ℝ) :
    relative (atThreshold Z z) b j ≤ frac bound := by
  have hd := h
  simp only [maxOK,Bool.and_eq_true,decide_eq_true_eq] at hd
  have le := physical rh early htheta done_ cap le_rfl (upper.trans_lt hd.1.2.1) b z
  have eq : state Z=w := by simp [state, done_]
  rw [eq] at le
  exact le.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (maxOK_bound h lower upper)) (Nat.cast_nonneg _))

theorem actualMain_of_certificate (rh : RiemannHypothesis) (early : EarlyTheta)
    (htheta : DyadicPrimeMass.Theta4) {L : ℝ} (hL : 2490≤L) {lo hi : ℕ}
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
    exact normalized_le (b:=false) rh early htheta done_ cap base l r _
  · intro k hk j l r
    exact normalized_le (b:=true) rh early htheta done_ cap (List.all_eq_true.mp marks k (List.mem_range.mpr hk)) l r _

/-- The complete set of archived slab windows with the added six early scores. -/
structure AllSlabs : Prop where
  early : Certified 1782 1787
  rest : ∀ i < 240, Certified (Slabs.lo i) (Slabs.hi i)

theorem actualMain_from_slabs (rh : RiemannHypothesis) (early : EarlyTheta)
    (htheta : DyadicPrimeMass.Theta4) (claims : AllSlabs) {L : ℝ} (hL : 2490≤L)
    (lower : 1782≤TailEarlyRows.cutoffScore L) (upper : TailEarlyRows.cutoffScore L≤6369) :
    ∃ cap, (exp ((31/250:ℝ)*L))^4≤(2:ℝ)^cap ∧ 0.00605<TailA10Upstream.actualMain L cap := by
  by_cases start : 1788≤TailEarlyRows.cutoffScore L
  · obtain ⟨i, index, lo, hi⟩ := Slabs.covers start upper
    exact ⟨Slabs.hi i, TailA10Upstream.cutoff_fits (TailA10Upstream.encloses (by linarith only [hL]) lo hi),
      actualMain_of_certificate rh early htheta hL lo hi (claims.rest i index)⟩
  · have hi : TailEarlyRows.cutoffScore L≤1787 := by omega
    exact ⟨1787, TailA10Upstream.cutoff_fits (TailA10Upstream.encloses (by linarith only [hL]) lower hi),
      actualMain_of_certificate rh early htheta hL lower hi claims.early⟩

open private masked_primes from LegendreP2.DyadicRosserSchedule

/-- Once the real cutoff fits, subsequent score packets vanish from the
actual prime sequence at that cutoff. -/
theorem atThreshold_stable {cut cap : ℕ} {x : ℝ} (order : cut≤cap)
    (fits : x^4≤(2:ℝ)^cut) : atThreshold cap x=atThreshold cut x := by
  induction cap,order using Nat.le_induction with
  | base => rfl
  | succ v cv ih =>
    unfold atThreshold at *
    rw [schedule,List.filter_append,ih]
    have empty : (maskedSteps (v+1) (noClip (v+1)) (primes (v+1))).filter
        (fun s => decide ((s.prime:ℝ)<x))=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro s hs
      obtain ⟨mem,small⟩ := List.mem_filter.mp hs
      have mem' : s.prime ∈ ((maskedSteps (v+1) (noClip (v+1)) (primes (v+1))).map SieveStep.prime) :=
        List.mem_map.mpr ⟨s,mem,rfl⟩
      rw [masked_primes] at mem'
      obtain ⟨pr,score⟩ := (primes_spec (by omega)).mp mem'
      have low : (s.prime:ℝ) < x := of_decide_eq_true small
      have pw := (pow_le_pow_left₀ (Nat.cast_nonneg s.prime) low.le 4).trans fits
      have sc : CompletePrimes.score s.prime≤cut := (score_iff pr.pos).mpr (by exact_mod_cast pw)
      omega
    rw [empty,List.nil_append]

open private TailA10Upstream.mainAt TailA10Upstream.ordinary from OppermannP2.Analytic.TailA10Upstream
open private TailA8Upstream.normalizedMain from OppermannP2.Analytic.TailA8Upstream

private theorem mainAt_eq_early_expression (L : ℝ) (P : Finset ℕ) (ss : List SieveStep) :
    TailA10Upstream.mainAt L P ss =
      TailA8Upstream.normalizedMain L P ss ⌊(11/20:ℝ)*L/(log 2/4)⌋₊
        (fun p => ⌊min (11/20-log (p:ℝ)/L) (2*(14/29-log (p:ℝ)/L))*L/(log 2/4)⌋₊) := by
  have height_eq (t : ℝ) : height t = min (11/20-t) (2*(14/29-t)) := by
    unfold height
    norm_num only [NestedModel.G, NestedModel.beta, Rat.cast_div, Rat.cast_ofNat]
    congr 1
    ring
  simp only [TailA10Upstream.mainAt,TailA8Upstream.normalizedMain,height_eq,delta]

theorem actualMain_eq_early {L : ℝ} (hL : 2490≤L)
    (lower : 1782≤TailEarlyRows.cutoffScore L) (upper : TailEarlyRows.cutoffScore L≤1787) :
    TailA10Upstream.actualMain L 1787=TailA8Upstream.earlyMain L (TailA8Upstream.markedPrimes L) := by
  let x := exp ((31/250:ℝ)*L)
  let P := TailA8Upstream.markedPrimes L
  have fits : x^4≤(2:ℝ)^1787 :=
    TailA10Upstream.cutoff_fits (TailA10Upstream.encloses (by linarith only [hL]) lower upper)
  have step := atThreshold_stable (cap:=1792) (by decide : 1787≤1792) fits
  exact (congrArg (TailA10Upstream.mainAt L P) step.symm).trans
    (mainAt_eq_early_expression L P (atThreshold 1792 x))

theorem earlyMain_from_slab (rh : RiemannHypothesis) (early : EarlyTheta)
    (htheta : DyadicPrimeMass.Theta4) (claim : Certified 1782 1787) {L : ℝ}
    (hL : 2490≤L) (lower : 1782≤TailEarlyRows.cutoffScore L) (upper : TailEarlyRows.cutoffScore L≤1787) :
    0.00605<TailA8Upstream.earlyMain L (TailA8Upstream.markedPrimes L) :=
  (actualMain_eq_early hL lower upper) ▸ actualMain_of_certificate rh early htheta hL lower upper claim

#print axioms actualMain_from_slabs
#print axioms earlyMain_from_slab

end

end OppermannP2.TailA8Repriced
