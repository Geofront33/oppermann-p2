import PureMarkWindow1398
import ShiftedMainAt968
import ShiftedWindowAt968
import TailHeight
import WindowMassCount
import OppermannP2.Analytic.ScoreSieveReduction
import OppermannP2.Analytic.CompactThetaVerified

/-! The lower entrance to the pointwise counting argument, conditional on
a single uniform estimate for the actual low part of the shifted remainder. -/

namespace OppermannP2.LoweredThresholdBridge1398

open Real Finset TentTailCount ScoreSieveFirstLayer ScoreSieveAverage ScoreSieveShiftedMass
open ScoreSievePhysicalAxes (ordinarySet)
open HeadTailHighMarkSupport (selected High)
open HeadTailHighMarkRemainder (highContribution payoff remainder_eq_high_add_low)
open TailHeight (height2 height2_log)
open private holdsAt_of_counts from OppermannP2.Analytic.ScoreSieveReduction
open scoped Classical

noncomputable section

/-- Any bound uniform in the positive-mass terminal assignments remains
valid after the Euler law is averaged. The shift is averaged inside each
fixed terminal assignment. -/
theorem spatial_of_scores_with {n A B : ℕ} {fee : ℝ} (rem : ℕ → (ℕ → ℤ) → ℝ)
    (estimate : ∀ terminal, (∀ p ∈ ordinarySet (reference n),
      ∃ w > 0, (terminal p,w) ∈ EulerScoreLaw.law p) →
      |triangularMean (shiftWidth (logReference n)) (fun s => rem s terminal)| ≤
        (halfRadius (B-A) * Volume.sieveVolume (cutoff n)) * fee) :
    |triangularMean (shiftWidth (logReference n)) (fun s =>
        average EulerScoreLaw.law (primesBelow (cutoff n)) (rem s))| ≤
      (halfRadius (B-A) * Volume.sieveVolume (cutoff n)) * fee := by
  let primes := primesBelow (cutoff n)
  let shiftSize := shiftWidth (logReference n)
  let E : ℝ := (halfRadius (B-A) * Volume.sieveVolume (cutoff n)) * fee
  let f (terminal : ℕ → ℤ) := triangularMean shiftSize (fun s => rem s terminal)
  have ps := primesBelow_spec (cutoff n)
  have nonneg (p : ℕ) (hp : p ∈ primes) (entry : ℤ × ℝ) (he : entry ∈ EulerScoreLaw.law p) :
      0 ≤ entry.2 :=
    EulerScoreLaw.law_nonneg (by have := ((ps.complete p).mp hp).2.1; omega) he
  have each (terminal : ℕ → ℤ)
      (choices : ∀ p ∈ primes, ∃ w > 0, (terminal p,w) ∈ EulerScoreLaw.law p) :
      |f terminal| ≤ E := by
    apply estimate
    intro p hp
    apply choices p
    simpa only [ordinarySet, List.mem_toFinset] using hp
  have commute :
      triangularMean shiftSize (fun s => average EulerScoreLaw.law primes (rem s)) =
        average EulerScoreLaw.law primes f := by
    change _ = average EulerScoreLaw.law primes
      (fun c => triangularMean shiftSize (fun s => rem s c))
    simp only [triangularMean, div_eq_inv_mul, average_mul,
      average_sum (law := EulerScoreLaw.law) (primes := primes) ps.normalized]
  change |triangularMean shiftSize (fun s => average EulerScoreLaw.law primes
    (rem s))| ≤ E
  rw [commute]
  apply abs_le.mpr
  constructor
  · rw [← average_const ps.normalized (-E)]
    exact average_mono ps.nodup nonneg (fun c h => (abs_le.mp (each c h)).1)
  · rw [← average_const ps.normalized E]
    exact average_mono ps.nodup nonneg (fun c h => (abs_le.mp (each c h)).2)

theorem spatial_of_scores {n A B : ℕ} {fee : ℝ}
    (estimate : ∀ terminal, (∀ p ∈ ordinarySet (reference n),
      ∃ w > 0, (terminal p,w) ∈ EulerScoreLaw.law p) →
      |triangularMean (shiftWidth (logReference n)) (fun s => residue n A B s terminal)| ≤
        (halfRadius (B-A) * Volume.sieveVolume (cutoff n)) * fee) :
    |triangularMean (shiftWidth (logReference n)) (fun s =>
        average EulerScoreLaw.law (primesBelow (cutoff n)) (residue n A B s))| ≤
      (halfRadius (B-A) * Volume.sieveVolume (cutoff n)) * fee :=
  spatial_of_scores_with (residue n A B) estimate

def lowContribution (n A B s : ℕ) (terminal : ℕ → ℤ) : ℝ :=
  ∑ a ∈ (selected n s terminal).filter (fun a => ¬ High (reference n) a.1),
    payoff n A B terminal a

/-- A height-uniform target on the same support, for every admissible
positive-mass terminal assignment. -/
def LowBoundWith (lowFee : ℝ) (n A B : ℕ) : Prop :=
  ∀ terminal, (∀ p ∈ ordinarySet (reference n),
    ∃ w > 0, (terminal p,w) ∈ EulerScoreLaw.law p) →
    |triangularMean (shiftWidth (logReference n)) (fun s => lowContribution n A B s terminal)| ≤
      lowFee * ((halfRadius (B-A):ℝ)*Volume.sieveVolume (cutoff n))

abbrev LowBound := LowBoundWith 0.0063

theorem count_of_low_bound_with {n A B : ℕ} {lowFee totalFee divisor : ℝ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (height : 1398 ≤ height2 n)
    (length : 0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (enough : 0.0004+lowFee ≤ totalFee)
    (reserve : (112/125:ℝ)/divisor <
      (0.00681-totalFee-(112/125:ℝ)*0.000001)*(0.49*0.56/(31/250)))
    (net : 0 ≤ 0.00681-totalFee-(112/125:ℝ)*0.000001)
    (low : LowBoundWith lowFee n A B) :
    ((B-A:ℕ):ℝ)/(divisor*logReference n) <
      (((Ioo A B).filter (fun m => IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p)).card:ℝ) := by
  have hL := ShiftedWindowAt968.log_floor height
  obtain ⟨xp,wide,_,_,radius⟩ := ShiftedWindowAt968.window_parameters hn ha hab.le hb hL length
  obtain ⟨rounded,_,rBeta⟩ := ShiftedWindowAt968.rounded_radius hL length
  have lp : 0 < logReference n := by linarith only [hL]
  have large : 3 ≤ cutoff n := by
    have raw : (3:ℝ) ≤ (31/250:ℝ)*logReference n+1 := by linarith only [hL]
    exact raw.trans (add_one_le_exp _)
  have scale : logReference n = height2 n*log 2 := by
    exact (height2_log n).symm
  have root : sqrt (reference n) = (2:ℝ)^(height2 n/2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos xp, rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    change exp (logReference n*(1/2:ℝ)) = exp (log 2*(height2 n/2))
    rw [scale]
    congr 1
    ring
  have radius' : 0.4851*(2:ℝ)^(height2 n/2) ≤ (halfRadius (B-A):ℝ) := by
    rw [← root]
    exact (mul_le_mul_of_nonneg_right (by norm_num : (0.4851:ℝ) ≤ 0.4949) (sqrt_nonneg _)).trans radius
  have volume : (0.56:ℝ)/((31/250:ℝ)*logReference n) ≤ Volume.sieveVolume (cutoff n) := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<(31/250:ℝ)*logReference n)).mpr
    convert (ShiftedMainGeometry.volume_lower_at_968 theta hL).le using 1
    norm_num
  have vol' : (0.56:ℝ)/(0.124*(height2 n*log 2)) ≤ Volume.sieveVolume (cutoff n) := by
    rw [← scale, show (0.124:ℝ)=31/250 by norm_num]
    exact volume
  have rV : 0 ≤ (halfRadius (B-A):ℝ)*Volume.sieveVolume (cutoff n) :=
    mul_nonneg (Nat.cast_nonneg _) (Volume.sieveVolume_pos _).le
  have spatial := spatial_of_scores (n:=n) (A:=A) (B:=B) (fee:=totalFee) (by
    intro terminal choices
    have whole : (fun s => residue n A B s terminal) = (fun s =>
        highContribution n A B s terminal + lowContribution n A B s terminal) :=
      funext fun s => remainder_eq_high_add_low
    rw [whole, mean_add]
    have high := PureMarkWindow1398.high_on_ray theta hn ha hab.le hb wide height large choices scale radius' vol'
    calc
      _ ≤ _ := abs_add_le ..
      _ ≤ 0.0004*((halfRadius (B-A):ℝ)*Volume.sieveVolume (cutoff n)) +
          lowFee*((halfRadius (B-A):ℝ)*Volume.sieveVolume (cutoff n)) :=
        add_le_add high (low terminal choices)
      _ = (0.0004+lowFee)*((halfRadius (B-A):ℝ)*Volume.sieveVolume (cutoff n)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right enough rV).trans_eq (mul_comm _ _))
  have mass := mass_of_averaged_bounds lp large
    (ShiftedMainAt968.shifted_main_at_968 theta hL).le (abs_le.mp spatial).1
  have square := (ShiftedWindowAt968.square_count_small_at_968 ha hab.le hb theta hL rBeta).le
  exact WindowMassCount.rough_count_from_normalized_bounds hn ha hab hb lp rounded volume
    (by convert mass using 1; ring) (by simpa only [mul_assoc] using square) reserve net

theorem count_of_low_bound {n A B : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (height : 1398 ≤ height2 n)
    (length : 0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ))
    (low : LowBound n A B) :
    ((B-A:ℕ):ℝ)/(6500*logReference n) <
      (((Ioo A B).filter (fun m => IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p)).card:ℝ) :=
  count_of_low_bound_with (totalFee:=0.006746) theta hn ha hab hb height length
    (by norm_num) (by norm_num) (by norm_num) low

theorem holdsAt_of_low_ray
    (low : ∀ {n A B : ℕ}, 2 ≤ n → n^2 ≤ A → A < B → B ≤ n^2+2*n →
      1398 ≤ height2 n → 0.99 * sqrt (reference n) ≤ ((B-A:ℕ):ℝ) → LowBound n A B)
    {n : ℕ} (lo : Nat.sqrt (2^1398) ≤ n) : HoldsAt n := by
  apply holdsAt_of_counts (by decide : 16 ≤ 1398) lo (by norm_num : (0:ℝ) ≤ 6500)
  intro side ha hab hb hn h length
  have height : 1398 ≤ height2 n := by
    apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1:ℝ) < 2))
    simpa only [height2_log, Nat.cast_ofNat] using h
  have hn' : 2 ≤ n := by omega
  have count := count_of_low_bound CompactThetaCount.theta4 hn' ha hab hb height length
    (low hn' ha hab hb height length)
  refine count.trans_le ?_
  exact_mod_cast card_le_card (fun m hm =>
    mem_filter.mpr ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2.1⟩ :
    (Ioo (TailModel.ends n side).1 (TailModel.ends n side).2).filter
      (fun m => IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p) ⊆
    (Ioo (TailModel.ends n side).1 (TailModel.ends n side).2).filter IsP2)

#print axioms count_of_low_bound
#print axioms holdsAt_of_low_ray

end
end OppermannP2.LoweredThresholdBridge1398
