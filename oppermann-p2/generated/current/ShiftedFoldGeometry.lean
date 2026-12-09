import ShiftedActualProjection
import OccupiedWindowDensity

/-! A large short coordinate forces all prime factors of its paired long
coordinate at or above the strip edge. Projecting a box onto its long axis
preserves this fact since each projected column has a witness in the box. -/

namespace OppermannP2.ShiftedFoldGeometry

open Finset Real TentTailCount ScoreSievePhysicalAxes
open ScoreSieveDyadicBudget (gross)
open EulerScoreLaw (law delta)
open HeadTailPairDensity (mem_primeBand)
open TailHeight (height2 height2_log)
open LegendreP2.FullScore (Cell)
open ShiftedActualProjection (longCoordinatesAt index pointsAt)
open scoped Classical

noncomputable section

/-- When both the short bin and the strip are above the ordinary cutoff,
every prime in a projected long coordinate is at least the strip edge. -/
theorem long_prime_ge_edge {n c p : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {b sigma : ℝ} (height : 1 ≤ logReference n) (bhi : b ≤ 0.467)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (shortCut : (31/250:ℝ) < 3*(gross-b)/2-sigma)
    (longCut : (gross-b)/2-sigma ≤ (31/250:ℝ))
    (near : (3*(gross-b)/2)*height2 n-(k.2:ℝ) ≤ sigma*height2 n)
    (hc : c ∈ longCoordinatesAt n b terminal k) (hp : p.Prime) (pdvd : p ∣ c) :
    exp (((gross-b)/2-sigma)*logReference n-delta) ≤ (p:ℝ) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  obtain ⟨pair,level⟩ := mem_filter.mp hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp pair
  let L := logReference n
  let edge := ((gross-b)/2-sigma)*L-delta
  let N := (2:ℕ)^k.2
  have Lp : 0 < L := (by norm_num : (0:ℝ) < 1).trans_le height
  have log2p : 0 < log 2 := log_pos (by norm_num)
  have jlog : log (N:ℝ) = (k.2:ℝ)*log 2 := by
    dsimp [N]
    push_cast
    rw [log_pow]
  have lower : (3*(gross-b)/2-sigma)*L ≤ log (N:ℝ) := by
    have key : (3*(gross-b)/2-sigma)*height2 n ≤ (k.2:ℝ) := by
      linarith only [near,show
        (3*(gross-b)/2-sigma)*height2 n =
          (3*(gross-b)/2)*height2 n-sigma*height2 n by ring]
    rw [jlog,show L = height2 n*log 2 from (height2_log n).symm,←mul_assoc]
    exact mul_le_mul_of_nonneg_right key log2p.le
  have cutoff : exp ((31/250:ℝ)*L) < (N:ℝ) := by
    apply (lt_log_iff_exp_lt (by dsimp [N]; positivity)).mp
    exact (mul_lt_mul_of_pos_right shortCut Lp).trans_le lower
  have geom := OccupiedBoxGeometry.source_geometry_at height bhi choices ha
  have shortIndex : (encode a).1.log2 = k.2 := congrArg Prod.snd level
  have within : (N:ℝ) ≤ (product a.2.1:ℝ) := by
    have lo := ((Nat.log2_eq_iff geom.2.1.ne').mp shortIndex).1
    exact_mod_cast lo
  change p ∣ a.1 * product a.2.2 at pdvd
  change exp edge ≤ _
  rcases hp.dvd_mul.mp pdvd with mark | middle
  · have marked : a.1 ∈ ScoreSievePhysical.markedPrimes L := by
      rcases mem_insert.mp geom.1.mark with one | marked
      · exact (hp.not_dvd_one (one ▸ mark)).elim
      · exact marked
    have band := ScoreSievePhysical.mem_markedPrimes.mp marked
    rw [(Nat.prime_dvd_prime_iff_eq hp band.1).mp mark]
    have ltCut : edge < (31/250:ℝ)*L := by
      have cut := mul_le_mul_of_nonneg_right longCut Lp.le
      dsimp [edge]
      linarith only [cut,show 0 < delta by norm_num [delta]]
    exact (exp_le_exp.mpr ltCut.le).trans
      (by simpa only [ScoreSieveMarked.ordinaryHeight] using band.2.1)
  · obtain ⟨q,hq,div⟩ := (hp.prime.dvd_finsetProd_iff id).mp middle
    have band := mem_primeBand.mp (OccupiedWindowDensity.middle_above_cutoff_at
      height bhi choices ha cutoff within hq)
    rw [(Nat.prime_dvd_prime_iff_eq hp band.1).mp div]
    apply le_trans _ band.2.1
    apply exp_le_exp.mpr
    dsimp only [edge]
    linarith only [lower,show
      ((gross-b)/2-sigma)*L =
        (gross-b)*L/2-(3*(gross-b)/2)*L+(3*(gross-b)/2-sigma)*L by ring]

/-- A nonidentity divisor below the strip edge cannot occur in any column
of such a box. This is the live-support exclusion used by the fold sum. -/
theorem long_divisor_ge_edge {n c e : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {b sigma : ℝ} (height : 1 ≤ logReference n) (bhi : b ≤ 0.467)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (shortCut : (31/250:ℝ) < 3*(gross-b)/2-sigma)
    (longCut : (gross-b)/2-sigma ≤ (31/250:ℝ))
    (near : (3*(gross-b)/2)*height2 n-(k.2:ℝ) ≤ sigma*height2 n)
    (hc : c ∈ longCoordinatesAt n b terminal k) (he : 1 < e) (edvd : e ∣ c) :
    exp (((gross-b)/2-sigma)*logReference n-delta) ≤ (e:ℝ) := by
  obtain ⟨p,prime,pdvd⟩ := Nat.exists_prime_and_dvd (ne_of_gt he)
  exact (long_prime_ge_edge height bhi choices shortCut longCut near hc prime
    (pdvd.trans edvd)).trans (by exact_mod_cast Nat.le_of_dvd (by omega : 0 < e) pdvd)

def binEdge (n : ℕ) (b : ℝ) (j : ℕ) : ℝ :=
  (j:ℝ)*log 2-(gross-b)*logReference n-delta

/-- The strip can be specialized to its exact bin edge. Its lower bound
then moves linearly with the short dyadic index. -/
theorem long_divisor_ge_bin_edge {n c e : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    {b : ℝ} (height : 1 ≤ logReference n) (bhi : b ≤ 0.467)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (above : (31/250:ℝ)*height2 n < (k.2:ℝ))
    (markCut : (gross-b)/2 ≤ (31/250:ℝ))
    (hc : c ∈ longCoordinatesAt n b terminal k) (he : 1 < e) (edvd : e ∣ c) :
    exp (binEdge n b k.2) ≤ (e:ℝ) := by
  let h := height2 n
  let sigma := 3*(gross-b)/2-(k.2:ℝ)/h
  have h0 : 0 < h := div_pos ((by norm_num : (0:ℝ) < 1).trans_le height) (log_pos (by norm_num))
  have sj : (k.2:ℝ)/h*h = k.2 := div_mul_cancel₀ _ h0.ne'
  have above' : (31/250:ℝ) < (k.2:ℝ)/h := (lt_div_iff₀ h0).mpr above
  have shortCut : (31/250:ℝ) < 3*(gross-b)/2-sigma := by unfold sigma; linarith only [above']
  have box : k ∈ OccupiedSupport.boxesAt n 0 b terminal := by
    obtain ⟨x,hx,_⟩ := mem_image.mp hc
    obtain ⟨pair,level⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨x,pair,level⟩
  have cap := (OccupiedBoxGeometry.box_bounds_at height bhi choices box).2.1
  have cap' : (k.2:ℝ)/h ≤ 3*(gross-b)/2 :=
    (div_le_iff₀ h0).mpr (by simpa only [show gross=(0.55:ℝ) by norm_num [gross]] using cap)
  have longCut : (gross-b)/2-sigma ≤ (31/250:ℝ) := by
    unfold sigma
    linarith only [cap',markCut]
  have near : (3*(gross-b)/2)*h-(k.2:ℝ) ≤ sigma*h := by
    rw [show sigma*h=(3*(gross-b)/2)*h-(k.2:ℝ) by rw [show sigma=_ from rfl,sub_mul,sj]]
  have edgeEq : ((gross-b)/2-sigma)*logReference n-delta = binEdge n b k.2 := by
    unfold binEdge
    rw [←height2_log n]
    change ((gross-b)/2-sigma)*(h*log 2)-delta =
      (k.2:ℝ)*log 2-(gross-b)*(h*log 2)-delta
    have scaled : sigma*h=(3*(gross-b)/2)*h-(k.2:ℝ) := by
      dsimp only [sigma]
      rw [sub_mul,sj]
    linear_combination -log 2*scaled
  rw [←edgeEq]
  exact long_divisor_ge_edge height bhi choices shortCut longCut near hc he edvd

theorem long_divisor_ge_edge_1230 {n c e : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (height : 1 ≤ logReference n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (near : 0.1584*height2 n-(k.2:ℝ) ≤ 0.0225*height2 n)
    (hc : c ∈ longCoordinatesAt n 0.4444 terminal k) (he : 1 < e) (edvd : e ∣ c) :
    exp (0.0303*logReference n-delta) ≤ (e:ℝ) := by
  have top : 3*(gross-0.4444)/2 = (0.1584:ℝ) := by norm_num [gross]
  have edge : (gross-0.4444)/2-0.0225 = (0.0303:ℝ) := by norm_num [gross]
  simpa only [edge] using long_divisor_ge_edge height (by norm_num : (0.4444:ℝ) ≤ 0.467)
    choices (sigma:=0.0225) (by rw [top]; norm_num) (by rw [edge]; norm_num)
    (by rwa [top]) hc he edvd

#print axioms long_divisor_ge_edge_1230
#print axioms long_divisor_ge_bin_edge

end
end OppermannP2.ShiftedFoldGeometry
