import TaperedMain1027
import TaperedPureRay1027
import LoweredThresholdBridge1398
import WindowMassCount

/-! The tapered main term and the actual large-mark boxes are fully paid.
The only input to the count is the signed average of the unchanged low boxes. -/
namespace OppermannP2.D9TaperedCount1027

open Finset Real LegendreP2 TentTailCount
open ScoreSieveShiftedMass (triangularMean shiftWidth mean_add)
open TailHeight (height2 height2_log)
open PrefixCrossedMomentsAudit (dyad)
open ScoreSieveLevels (base)
open ScoreSievePhysicalAxes (ordinarySet)
open OccupiedSupport (boxesAt)
open MarkedBoundarySplit (lowBox)
open AdaptiveMarkedDepth (cap capAtSpatial)
open DyadicPrimeMass (Theta4)
open scoped Classical

noncomputable section

/- The frozen source replay uses the fixed-cap version of ScoreSieveShiftedMass.
   Its public mean and physical-weight lemmas also prove the variable-cap form. -/
open LegendreP2.NestedWeights ScoreSieveAverage ScoreSieveFirstLayer ScoreSievePhysical EulerScoreLaw in
open ScoreSieveShiftedMass (mean_const mean_mono mean_mul) in
private theorem mass_of_averaged_bounds_with_caps {n A B : ℕ} (lp : 0 < logReference n) (hz : 3 ≤ cutoff n)
    (baseCap : ℕ → ℕ) (markCap : ℕ → ℕ → ℕ) {main error : ℝ}
    (hmain : main ≤ triangularMean (shiftWidth (logReference n)) (fun s => harmonicAt n (baseCap s) (markCap s)))
    (herror : -(halfRadius (B-A) * Volume.sieveVolume (cutoff n) * error) ≤
      triangularMean (shiftWidth (logReference n)) (fun s =>
        average law (primesBelow (cutoff n)) (remainderAt n A B (baseCap s) (markCap s)))) :
    (main-error) * (halfRadius (B-A) * Volume.sieveVolume (cutoff n)) ≤ signedMass n A B := by
  let L := logReference n
  let ps := primesBelow (cutoff n)
  let W := shiftWidth L
  let C (s : ℕ) := combinedAt n A B (baseCap s) (markCap s)
  let rV : ℝ := halfRadius (B-A) * Volume.sieveVolume (cutoff n)
  let E (s : ℕ) := average law ps (remainderAt n A B (baseCap s) (markCap s))
  have primes := primesBelow_spec (cutoff n)
  have wpos : 0 < W := by simp [W,shiftWidth]
  have nonneg (p : ℕ) (hp : p ∈ ps) (entry : ℤ × ℝ) (hm : entry ∈ law p) :
      0 ≤ entry.2 :=
    law_nonneg (by have := ((primes.complete p).mp hp).2.1; omega) hm
  have individual (s : ℕ) : average law ps (C s) ≤ signedMass n A B := by
    rw [← average_const primes.normalized (signedMass n A B)]
    exact average_mono primes.nodup nonneg (fun terminal _ =>
      combined_at_le lp hz (baseCap s) (markCap s) terminal)
  have budget : triangularMean W (fun s => average law ps (C s)) ≤ signedMass n A B := by
    rw [← mean_const wpos (signedMass n A B)]
    exact mean_mono (fun u _ v _ => individual (u+v))
  have expand (s : ℕ) : average law ps (C s) = rV * harmonicAt n (baseCap s) (markCap s) + E s :=
    combined_average_at hz (baseCap s) (markCap s)
  simp_rw [expand] at budget
  rw [mean_add, mean_mul] at budget
  have rVN : 0 ≤ rV := mul_nonneg (Nat.cast_nonneg _) (Volume.sieveVolume_pos _).le
  have mainBound := mul_le_mul_of_nonneg_left hmain rVN
  change (main-error)*rV ≤ signedMass n A B
  rw [sub_mul]
  change -(rV*error) ≤ triangularMean W E at herror
  linarith only [budget, mainBound, herror]

private def residue (spatial : ℝ) (n A B s : ℕ) (terminal : ℕ → ℤ) : ℝ :=
  let L := logReference n
  ScoreSievePhysical.remainderAt n A B (base L-s) (fun p => capAtSpatial spatial L p-s) terminal

def LowBoxBudget (n A B : ℕ) (geometry fee : ℝ) : Prop :=
  2 ≤ B-A → 3 ≤ cutoff n → 0.4949*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ) →
  0.56 ≤ Volume.sieveVolume (cutoff n)*((31/250:ℝ)*logReference n) →
  ∀ terminal, (∀ q ∈ ordinarySet (reference n), ∃ w>0, (terminal q,w) ∈ EulerScoreLaw.law q) →
  |triangularMean (shiftWidth (logReference n)) (fun s =>
    ∑ k ∈ boxesAt n 0 geometry terminal, lowBox n A B s geometry (2/5) terminal k)| ≤
    fee*((halfRadius (B-A):ℝ)*Volume.sieveVolume (cutoff n))

theorem count_from_low_boxes_quantitative {n A B : ℕ} {geometry spatial main pureFee lowFee divisor : ℝ}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (height : 988 ≤ height2 n) (length : 0.99*sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (geometryLower : (2/5:ℝ) ≤ geometry) (spatialLower : 0.498 ≤ spatial)
    (harmonic : main ≤ triangularMean (shiftWidth (logReference n)) (fun s =>
      ScoreSievePhysical.harmonicAt n (base (logReference n)-s)
        (fun p => capAtSpatial spatial (logReference n) p-s)))
    (pureBudget : let h := height2 n
      PureMarkEndpointPrices.Vscale h*(TaperedPureScalar1027.diagonalBudget h+
        PureMarkEndpointPrices.positiveBudget h+PureMarkEndpointPrices.inverseBudget h+
        PureMarkEndpointPrices.thinBudget h) ≤ pureFee)
    (low : LowBoxBudget n A B geometry lowFee)
    (reserve : (112/125:ℝ)/divisor <
      (main-(pureFee+lowFee)-(112/125:ℝ)*0.000001)*(0.49*0.56/(31/250)))
    (net : 0 ≤ main-(pureFee+lowFee)-(112/125:ℝ)*0.000001) :
    ((B-A:ℕ):ℝ)/(divisor*logReference n) <
      (((Ioo A B).filter (fun m => IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p)).card:ℝ) := by
  let L := logReference n
  let V := Volume.sieveVolume (cutoff n)
  let r : ℝ := halfRadius (B-A)
  have hL : 600 ≤ L := by
    have h := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    rw [height2_log] at h
    linarith only [Real.log_two_gt_d9,h]
  have lp : 0 < L := by linarith only [hL]
  have vol : 0.56 ≤ V*((31/250:ℝ)*L) := by
    convert (ShiftedAddresses.volume_lower theta (by linarith only [hL])).le using 1
    norm_num
  have volDiv := (div_le_iff₀ (show 0 < (31/250:ℝ)*L by positivity)).mpr vol
  obtain ⟨xp,wide,_,_,radius⟩ := ShiftedWindowAt968.window_parameters_600 hn ha hab.le hb hL length
  obtain ⟨rounded,_,radiusSquare⟩ := ShiftedWindowAt968.rounded_radius_600 hL length
  have large : 3 ≤ cutoff n := by
    have raw : (3:ℝ) ≤ (31/250:ℝ)*L+1 := by linarith only [hL]
    exact raw.trans (add_one_le_exp _)
  have radiusDyad : 0.4949*dyad (height2 n/2) ≤ r := by
    have root : sqrt (reference n) = dyad (height2 n/2) := by
      unfold dyad
      rw [sqrt_eq_rpow,rpow_def_of_pos xp,rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
      change exp (L*(1/2:ℝ)) = exp (log 2*(height2 n/2))
      rw [show L = height2 n*log 2 from (height2_log n).symm]
      congr 1
      ring
    rwa [← root]
  have averageBound := LoweredThresholdBridge1398.spatial_of_scores_with
    (residue spatial n A B) (fee:=pureFee+lowFee) (by
      intro terminal choices
      have payPure := TaperedPureRay1027.pure_source_of_budget theta hn ha hab.le hb wide height spatialLower large choices
        (height2_log n).symm radiusDyad vol pureBudget
      have payLow := low wide large radiusDyad vol terminal choices
      simp_rw [residue, AdaptiveMarkedDepth.tapered_remainder_at _ _ _ _ _ spatialLower geometryLower lp large]
      rw [mean_add]
      exact (abs_add_le _ _).trans ((add_le_add payPure payLow).trans_eq (by ring)))
  have mass := mass_of_averaged_bounds_with_caps lp large
    (fun s => base L-s) (fun s p => capAtSpatial spatial L p-s) harmonic
    (abs_le.mp averageBound).1
  have square := (ShiftedWindowAt968.square_count_small_at_600 ha hab.le hb theta hL radiusSquare).le
  exact WindowMassCount.rough_count_from_normalized_bounds_with_main
    (main:=main) (fee:=pureFee+lowFee) (divisor:=divisor) hn ha hab hb lp rounded volDiv (by convert mass using 1; ring) (by simpa only [mul_assoc] using square)
    reserve net

theorem count_from_low_boxes_with {n A B : ℕ} {geometry spatial main pureFee lowFee : ℝ}
    (theta : Theta4) (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (height : 988 ≤ height2 n) (length : 0.99*sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (geometryLower : (2/5:ℝ) ≤ geometry) (spatialLower : 0.498 ≤ spatial)
    (harmonic : main ≤ triangularMean (shiftWidth (logReference n)) (fun s =>
      ScoreSievePhysical.harmonicAt n (base (logReference n)-s)
        (fun p => capAtSpatial spatial (logReference n) p-s)))
    (pureBudget : let h := height2 n
      PureMarkEndpointPrices.Vscale h*(TaperedPureScalar1027.diagonalBudget h+
        PureMarkEndpointPrices.positiveBudget h+PureMarkEndpointPrices.inverseBudget h+
        PureMarkEndpointPrices.thinBudget h) ≤ pureFee)
    (low : LowBoxBudget n A B geometry lowFee)
    (reserve : (112/125:ℝ)/12000 <
      (main-(pureFee+lowFee)-(112/125:ℝ)*0.000001)*(0.49*0.56/(31/250)))
    (net : 0 ≤ main-(pureFee+lowFee)-(112/125:ℝ)*0.000001) :
    ((B-A:ℕ):ℝ)/(12000*logReference n) <
      (((Ioo A B).filter (fun m => IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p)).card:ℝ) :=
  count_from_low_boxes_quantitative theta hn ha hab hb height length geometryLower spatialLower
    harmonic pureBudget low reserve net

theorem count_from_low_boxes {n A B : ℕ} (theta : Theta4)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (height : 1027 ≤ height2 n) (length : 0.99*sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (low : LowBoxBudget n A B 0.4444 0.01538) :
    ((B-A:ℕ):ℝ)/(12000*logReference n) <
      (((Ioo A B).filter (fun m => IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p)).card:ℝ) := by
  refine count_from_low_boxes_with (spatial:=0.498) (pureFee:=0.001033)
    theta hn ha hab hb (by linarith only [height]) length (by norm_num) le_rfl
    (TaperedMain1027.main_on_ray theta height).le ?_ low (by norm_num) (by norm_num)
  simp only [mul_add]
  linarith only [TaperedPureScalar1027.diagonal_cap height,TaperedPureScalar1027.positive_cap height,
    TaperedPureScalar1027.inverse_cap height,TaperedPureScalar1027.thin_cap height]

theorem count_from_low_boxes_1000 {n A B : ℕ} (theta : Theta4)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (height : 1000 ≤ height2 n) (length : 0.99*sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (low : LowBoxBudget n A B 0.4425 0.0152) :
    ((B-A:ℕ):ℝ)/(12000*logReference n) <
      (((Ioo A B).filter (fun m => IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p)).card:ℝ) := by
  refine count_from_low_boxes_with (spatial:=0.49895) (pureFee:=0.001348)
    theta hn ha hab hb (le_trans (by norm_num) height) length (by norm_num) (by norm_num)
    (TaperedMain1027.main_on_ray_1000 theta height).le ?_ low (by norm_num) (by norm_num)
  simp only [mul_add]
  linarith only [TaperedPureScalar1027.diagonal_cap_1000 height,TaperedPureScalar1027.positive_cap_1000 height,
    TaperedPureScalar1027.inverse_cap_1000 height,TaperedPureScalar1027.thin_cap_1000 height]

theorem count_from_low_boxes_988 {n A B : ℕ} (theta : Theta4)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (height : 988 ≤ height2 n) (length : 0.99*sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (low : LowBoxBudget n A B 0.442 0.01502) :
    ((B-A:ℕ):ℝ)/(12000*logReference n) <
      (((Ioo A B).filter (fun m => IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p)).card:ℝ) :=
  count_from_low_boxes_with (spatial:=0.49895) (pureFee:=0.001518)
    theta hn ha hab hb height length (by norm_num) (by norm_num)
    (TaperedMain1027.main_on_ray_988 theta height).le (TaperedPureScalar1027.budget_cap_988 height)
    low (by norm_num) (by norm_num)

theorem count_from_low_boxes_988_with {n A B : ℕ} {lowFee divisor : ℝ} (theta : Theta4)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (height : 988 ≤ height2 n) (length : 0.99*sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (low : LowBoxBudget n A B 0.442 lowFee)
    (reserve : (112/125:ℝ)/divisor <
      (0.01658-(0.001518+lowFee)-(112/125:ℝ)*0.000001)*(0.49*0.56/(31/250)))
    (net : 0 ≤ 0.01658-(0.001518+lowFee)-(112/125:ℝ)*0.000001) :
    ((B-A:ℕ):ℝ)/(divisor*logReference n) <
      (((Ioo A B).filter (fun m => IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p)).card:ℝ) :=
  count_from_low_boxes_quantitative (spatial:=0.49895) (pureFee:=0.001518)
    theta hn ha hab hb height length (by norm_num) (by norm_num)
    (TaperedMain1027.main_on_ray_988 theta height).le (TaperedPureScalar1027.budget_cap_988 height)
    low reserve net

#print axioms count_from_low_boxes_988
#print axioms count_from_low_boxes_1000
#print axioms count_from_low_boxes

end
end OppermannP2.D9TaperedCount1027
