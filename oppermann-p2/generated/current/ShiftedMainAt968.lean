import ShiftedMainGeometry
import ShiftedAddressesFromVolume
import ShiftedMainMarkMass
import ShiftedMainSensitivity
import TailHeight
import Batteries.Tactic.OpenPrivate

/-! The same shifted Richert average gives the positive main term on
the lower ray. Prime-mass and sensitivity budgets are kept as separate
reusable pieces. -/

namespace OppermannP2.ShiftedMainAt968

open Finset Real LegendreP2 TentTailCount ScoreSieveShiftedMass
open EulerScoreLaw ScoreSieveLevels ScoreSieveFirstLayer ScoreSieveHarmonic
open ScoreSieveMain (mean markCharge)
open ScoreSieveMarked (ordinaryHeight grossHeight spatialHeight lastHeight richert)
open ScoreSievePhysical (markedPrimes mem_markedPrimes harmonicAt)
open ScoreSieveShiftedHarmonic (maxShift baseParameter sensitivity)
open ShiftedMainGeometry (parameter_of_volume parameter_of_volume_with markedRatio
  positive_grid_of_delta_lt positive_grid_at_12_07)
open TailHeight (height2 height2_log)
open NestedAssembly (c₀)
open NestedLayers NestedBJS
open private upper_antitone_positive from OppermannP2.Analytic.ScoreSieveMain
open private ratio_shifted_le from OppermannP2.Analytic.ScoreSieveShiftedHarmonic

noncomputable section

private theorem shifted_base_lower {n s : ℕ} (lp : 0 < logReference n)
    (volume : (0.56:ℝ) ≤ Volume.sieveVolume (cutoff n)*(ordinaryHeight*logReference n))
    (depth : 12.07 ≤ (0.549:ℝ)*logReference n) (shift : delta*s ≤ maxShift*logReference n)
    (hz : 3 ≤ cutoff n) :
    c₀ * 1.22714 / baseParameter ≤ mean (cutoff n) (base (logReference n)-s) false := by
  let L := logReference n
  have lower : (0.549:ℝ)*L ≤ grossHeight*L-delta*s := by
    norm_num at shift ⊢
    linarith only [shift]
  have large : 12.07 ≤ grossHeight*L-delta*s := depth.trans lower
  rw [base, ← ScoreSieveShiftedCaps.gridLevel_shift]
  have scoreLe : baseParameter ≤ scoreParam (cutoff n) (gridLevel (grossHeight*L-delta*s)) := by
    apply (le_trans _ (parameter_of_volume lp volume large))
    have dpos : 0 < ordinaryHeight*L := mul_pos (by norm_num) lp
    have e : (0.549:ℝ)*L/(ordinaryHeight*L) = 0.549/ordinaryHeight := by
      field_simp [show L ≠ 0 from lp.ne']
    rw [baseParameter, ← e]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right lower dpos.le) (by norm_num)
  have two : 2 ≤ baseParameter := by norm_num
  have logBound := (LegendreP2.MainTerm.log_bounds (1057559/310000) 1.22714 1.22715 36
    (by norm_num) (by decide +kernel) (by decide +kernel)).1.le
  push_cast at logBound
  rw [show (1057559/310000:ℝ) = baseParameter-1 by norm_num] at logBound
  have gamma : 0 ≤ c₀ := (by norm_num : (0:ℝ) ≤ 3.562).trans NestedModel.gamma_lower
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left logBound gamma) (by norm_num)).trans
    ((lower_envelope normalized_sieve.1 two).trans
      (lower_mass hz (primesBelow_spec _) (positive_grid_at_12_07 large) two scoreLe))

private theorem marked_upper_price {r s ρ : ℝ} (rp : 0 < r) (rhi : r ≤ 3.5)
    (ratioPos : 0 < ρ) (ratioLe : ρ ≤ 1) (order : ρ*r ≤ s) :
    ordinaryUpper s ≤ c₀*(1+(max 0 (r-3))^2/4)/(ρ*r) := by
  have lo : 0 < ρ*r := mul_pos ratioPos rp
  apply (upper_antitone_positive lo order).trans
  have cp : 0 ≤ c₀ := by unfold c₀; positivity
  have shrink : ρ*r ≤ r := by simpa only [one_mul] using mul_le_mul_of_nonneg_right ratioLe rp.le
  by_cases one : 1 ≤ ρ*r
  · have model := upper_envelope normalized_sieve.1 one
    have limit : ¬ 3.5 < ρ*r := not_lt_of_ge (shrink.trans rhi)
    rw [upperFunction,ite_eq_right limit] at model
    apply model.trans
    apply div_le_div_of_nonneg_right _ lo.le
    apply mul_le_mul_of_nonneg_left _ cp
    have sq := pow_le_pow_left₀ (le_max_left 0 (ρ*r-3))
      (max_le_max le_rfl (sub_le_sub_right shrink 3)) 2
    exact add_le_add le_rfl (div_le_div_of_nonneg_right sq (by norm_num))
  · rw [normalized_sieve.1.upper_initial _ lo (by linarith [lt_of_not_ge one])]
    apply div_le_div_of_nonneg_right _ lo.le
    nlinarith only [mul_nonneg cp (sq_nonneg (max 0 (r-3)))]

def weightAtDepth (d : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1-richert*t)*(1+(max 0 (d t/ordinaryHeight-3))^2/4)/(d t/ordinaryHeight)

def sensitivityAtDepth (d : ℝ → ℝ) (t : ℝ) : ℝ :=
  weightAtDepth d t/(d t-maxShift)

private theorem shifted_mark_upper_with (dAt : ℝ → ℝ)
    (depthLower : ∀ t ≤ lastHeight, (0.01494:ℝ) ≤ dAt t)
    (depthUpper : ∀ t, dAt t ≤ grossHeight-t) {n p s : ℕ} {floor ρ : ℝ} (lp : 0 < logReference n)
    (volume : (0.56:ℝ) ≤ Volume.sieveVolume (cutoff n)*(ordinaryHeight*logReference n))
    (depth : floor ≤ (0.01494-maxShift)*logReference n) (floorPos : delta < floor)
    (ratioPos : 0 < ρ) (ratioLe : ρ ≤ 1) (safe : ρ ≤ (1-delta/floor)*0.56/constant)
    (shift : delta*s ≤ maxShift*logReference n)
    (hz : 3 ≤ cutoff n) (hp : p ∈ markedPrimes (logReference n)) :
    let L := logReference n
    let x := delta*s/L
    let t := log p/L
    markCharge L p * mean (cutoff n) (gridLevel (dAt t*L) - s) true ≤
      (c₀/ρ) * (weightAtDepth dAt t/p + x*(sensitivityAtDepth dAt t/p)) := by
  dsimp only
  let L := logReference n
  let x := delta*s/L
  let t := log p/L
  let d := dAt t
  let b := 1 + (max 0 (d/ordinaryHeight-3))^2/4
  let b' := 1 + (max 0 ((d-x)/ordinaryHeight-3))^2/4
  obtain ⟨prime,lo,hi⟩ := mem_markedPrimes.mp hp
  have pp : (0:ℝ) < p := by exact_mod_cast prime.pos
  have tlo : ordinaryHeight ≤ t := (le_div_iff₀ lp).mpr
    (by simpa only [log_exp] using log_le_log (exp_pos (ordinaryHeight*L)) lo)
  have thi : t ≤ lastHeight := (div_le_iff₀ lp).mpr
    (by simpa only [log_exp] using log_le_log pp hi.le)
  have x0 : 0 ≤ x := by dsimp [x]; positivity
  have xhi : x ≤ maxShift := (div_le_iff₀ lp).mpr shift
  have dBound : (0.01494:ℝ) ≤ d := depthLower t thi
  have dmin : maxShift < d := (by norm_num : maxShift < 0.01494).trans_le dBound
  have dx : 0 < d-x := by linarith only [dmin,xhi]
  have ex : (d-x)*L = d*L-delta*s := by
    dsimp only [x]
    rw [sub_mul, div_mul_cancel₀ _ lp.ne']
  have e : (d*L-delta*s)/(ordinaryHeight*L) = (d-x)/ordinaryHeight := by
    rw [← ex]
    field_simp [show L ≠ 0 from lp.ne']
  have levelBound : (0.01494-maxShift)*L ≤ d*L-delta*s := by
    rw [sub_mul]
    exact sub_le_sub (mul_le_mul_of_nonneg_right dBound lp.le) shift
  have capLarge := depth.trans levelBound
  have floorPositive := (by norm_num : (0:ℝ) < delta).trans floorPos
  have param := parameter_of_volume_with lp volume floorPositive capLarge safe
  rw [e] at param
  have small : (d-x)/ordinaryHeight ≤ 3.5 := by
    have minBound : d ≤ grossHeight-t := depthUpper t
    exact (div_le_iff₀ (by norm_num : 0 < ordinaryHeight)).mpr
      (by norm_num at minBound tlo ⊢; linarith only [minBound,tlo,x0])
  have pos : 0 < (d-x)/ordinaryHeight := div_pos dx (by norm_num)
  have mass := (upper_mass hz (primesBelow_spec _) (positive_grid_of_delta_lt (floorPos.trans_le capLarge))).trans
    (marked_upper_price pos small ratioPos ratioLe param)
  have debit : 0 ≤ markCharge L p :=
    div_nonneg (by norm_num [markCharge]; dsimp [t] at thi; nlinarith only [thi]) pp.le
  have num : b' ≤ b := by
    unfold b' b
    have order : (d-x)/ordinaryHeight-3 ≤ d/ordinaryHeight-3 := by
      norm_num
      linarith only [x0]
    have sq := pow_le_pow_left₀ (le_max_left 0 ((d-x)/ordinaryHeight-3))
      (max_le_max le_rfl order) 2
    linarith only [sq]
  have cm : 0 ≤ c₀ := (by norm_num : (0:ℝ) ≤ 3.562).trans NestedModel.gamma_lower
  rw [← ScoreSieveShiftedCaps.gridLevel_shift]
  refine (mul_le_mul_of_nonneg_left mass debit).trans ?_
  change markCharge L p * (c₀*b'/(ρ*((d-x)/ordinaryHeight))) ≤ _
  have denom : 0 ≤ ρ*((d-x)/ordinaryHeight) := (mul_pos ratioPos pos).le
  apply (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left num cm) denom) debit).trans
  have dpos : 0 < d := (by norm_num : (0:ℝ) < maxShift).trans dmin
  have w0 : 0 ≤ weightAtDepth dAt t := by
    have w : 0 ≤ 1-richert*t := by norm_num at thi ⊢; linarith only [thi]
    unfold weightAtDepth
    exact div_nonneg (mul_nonneg w (by positivity)) (div_pos dpos (by norm_num)).le
  change markCharge L p * (c₀*b/(ρ*((d-x)/ordinaryHeight))) ≤
    (c₀/ρ) * (weightAtDepth dAt t/p + x*(sensitivityAtDepth dAt t/p))
  calc
    _ = (c₀/ρ) * (weightAtDepth dAt t/p) * (d/(d-x)) := by
      have dn : d ≠ 0 := dpos.ne'
      unfold weightAtDepth
      rw [show 1 + (max 0 (d/ordinaryHeight-3))^2/4 = b from rfl]
      have charge : markCharge L p = (1-richert*t)/p := rfl
      rw [charge, show dAt t = d from rfl]
      field_simp [dn, dx.ne', pp.ne', ratioPos.ne']
    _ ≤ (c₀/ρ) * (weightAtDepth dAt t/p) * (1+x/(d-maxShift)) :=
      mul_le_mul_of_nonneg_left (ratio_shifted_le dmin x0 xhi)
        (mul_nonneg (div_nonneg cm ratioPos.le) (div_nonneg w0 pp.le))
    _ = _ := by
      unfold sensitivityAtDepth
      change _ = (c₀/ρ) * (_ + x*((weightAtDepth dAt t/(d-maxShift))/p))
      ring

/-- The only height-dependent inputs are the marked floor and the two
prime sums. The ordinary score loss and shift averaging are shared. -/
theorem shifted_main_of_budgets_with (dAt : ℝ → ℝ)
    (depthLower : ∀ t ≤ lastHeight, (0.01494:ℝ) ≤ dAt t)
    (depthUpper : ∀ t, dAt t ≤ grossHeight-t) {n : ℕ} {floor ρ target markMass shiftCost : ℝ}
    (theta : DyadicPrimeMass.Theta4) (height : 124 ≤ logReference n)
    (depth : floor ≤ (0.01494-maxShift)*logReference n) (floorPos : delta < floor)
    (ratioPos : 0 < ρ) (ratioLe : ρ ≤ 1) (safe : ρ ≤ (1-delta/floor)*0.56/constant)
    (integral : (∑ p ∈ markedPrimes (logReference n), weightAtDepth dAt (log p/logReference n)/p) ≤ markMass)
    (marks : (∑ p ∈ markedPrimes (logReference n), sensitivityAtDepth dAt (log p/logReference n)/p) ≤ shiftCost)
    (costNonneg : 0 ≤ shiftCost)
    (targetNonneg : 0 ≤ target)
    (budget : target < 3.562*(0.896*1.22714/baseParameter-(markMass+shiftCost/2000)/ρ)) :
    target < triangularMean (shiftWidth (logReference n)) (fun s => harmonicAt n (base (logReference n)-s)
      (fun p => gridLevel (dAt (log p/logReference n)*logReference n)-s)) := by
  let L := logReference n
  let W := shiftWidth L
  let P := markedPrimes L
  let u : ℝ := 0.896 * 1.22714 / baseParameter - markMass/ρ
  let v : ℝ := shiftCost/ρ
  have lp : 0 < L := by linarith only [height]
  have volume : (0.56:ℝ) ≤ Volume.sieveVolume (cutoff n)*(ordinaryHeight*L) := by
    simpa only [show (0.56:ℝ)=14/25 by norm_num] using (ShiftedAddresses.volume_lower theta height).le
  have baseDepth : (12.07:ℝ) ≤ 0.549*L := by linarith only [height]
  have hz : 3 ≤ cutoff n := by
    have e : (3:ℝ) ≤ ordinaryHeight*L+1 := by norm_num at height ⊢; linarith only [height]
    exact e.trans (add_one_le_exp _)
  have wpos : 0 < W := by simp [W,shiftWidth]
  have cm : 0 ≤ c₀ := (by norm_num : (0:ℝ) ≤ 3.562).trans NestedModel.gamma_lower
  have one (s : ℕ) (ss : delta*s ≤ maxShift*L) : c₀ * (u-v*(delta*(s:ℝ)/L)) ≤ harmonicAt n (base L-s) (fun p => gridLevel (dAt (log p/L)*L)-s) := by
    let x := delta*s/L
    have x0 : 0 ≤ x := by dsimp [x]; positivity
    have weighted := sum_le_sum (fun p hp =>
      shifted_mark_upper_with dAt depthLower depthUpper lp volume depth floorPos ratioPos ratioLe safe ss hz hp)
    rw [← mul_sum, sum_add_distrib, ← mul_sum] at weighted
    have cap := mul_le_mul_of_nonneg_left
      (add_le_add integral (mul_le_mul_of_nonneg_left marks x0))
      (div_nonneg cm ratioPos.le)
    have baseBound := mul_le_mul_of_nonneg_left (shifted_base_lower lp volume baseDepth ss hz)
      (by norm_num : (0:ℝ) ≤ 0.896)
    change c₀ * (u-v*x) ≤ 0.896 * mean (cutoff n) (base L-s) false -
      ∑ p ∈ P, markCharge L p * mean (cutoff n) (gridLevel (dAt (log p/L)*L)-s) true
    refine (le_of_eq ?_).trans (sub_le_sub baseBound (weighted.trans cap))
    dsimp only [u,v]
    ring
  have shiftAvg : triangularMean W (fun s => delta * (s:ℝ)/L) ≤ 1/2000 :=
    mean_level_loss lp
  have lower := mean_mono (W:=W) (f:=fun s => c₀ * (u-v*(delta*(s:ℝ)/L))) (g:=(fun s => harmonicAt n (base (logReference n)-s)
      (fun p => gridLevel (dAt (log p/logReference n)*logReference n)-s))) (fun a ha b hb =>
    one (a+b) (by
      have size := ScoreSieveShiftedCaps.shift_size ha hb lp.le
      have scaleEq : maxShift*L = L/1000 := by dsimp [maxShift]; ring
      rw [scaleEq]
      exact size))
  rw [mean_mul, mean_sub, mean_const wpos, mean_mul] at lower
  have vpos : 0 ≤ v := div_nonneg costNonneg ratioPos.le
  have positiveBudget : target < 3.562*(u-v*(1/2000)) := by
    have combine : u-v*(1/2000) = 0.896*1.22714/baseParameter-(markMass+shiftCost/2000)/ρ := by
      dsimp [u,v]
      ring
    rwa [combine]
  have positive : 0 ≤ u-v*(1/2000) := by linarith only [targetNonneg,positiveBudget]
  have cmp : c₀*(u-v*(1/2000)) ≤ triangularMean W (fun s => harmonicAt n (base (logReference n)-s)
      (fun p => gridLevel (dAt (log p/logReference n)*logReference n)-s)) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left shiftAvg vpos) _) cm).trans lower
  have cc := mul_le_mul_of_nonneg_right NestedModel.gamma_lower positive
  exact positiveBudget.trans_le (cc.trans cmp)

private theorem shifted_main_of_budgets {n : ℕ} {floor ρ target : ℝ}
    (theta : DyadicPrimeMass.Theta4) (height : 124 ≤ logReference n)
    (depth : floor ≤ (0.01494-maxShift)*logReference n) (floorPos : delta < floor)
    (ratioPos : 0 < ρ) (ratioLe : ρ ≤ 1) (safe : ρ ≤ (1-delta/floor)*0.56/constant)
    (firstLog : 90 ≤ ordinaryHeight*logReference n)
    (marks : (∑ p ∈ markedPrimes (logReference n), sensitivity (log p/logReference n)/p) ≤ 1.028)
    (targetNonneg : 0 ≤ target)
    (budget : target < 3.562*(0.896*1.22714/baseParameter-(0.24592282+1.028/2000)/ρ)) :
    target < triangularMean (shiftWidth (logReference n)) (harmonic n) := by
  exact shifted_main_of_budgets_with markedExponent (fun t hi => by
      apply le_min <;> norm_num at hi ⊢ <;> linarith only [hi]) (fun _ => min_le_left _ _)
    theta height depth floorPos ratioPos ratioLe safe
    (ShiftedMainMarkMass.marked_prime_mass_lt_from_90 theta firstLog _
      (fun p hp => let ⟨pprime,low,high⟩ := mem_markedPrimes.mp hp; ⟨pprime,low,high.le⟩)).le
    marks (by norm_num) targetNonneg budget

theorem shifted_main_at_846 {n : ℕ} (theta : DyadicPrimeMass.Theta4)
    (height : 846 ≤ logReference n) :
    0.00681 < triangularMean (shiftWidth (logReference n)) (harmonic n) := by
  refine shifted_main_of_budgets (floor := 11.79) (ρ := markedRatio) theta
    (by linarith only [height]) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ (ShiftedMainSensitivity.marked_sensitivity_at_846 theta height) (by norm_num) (by norm_num)
  · norm_num
    linarith only [height]
  · norm_num
    linarith only [height]

theorem shifted_main_at_746 {n : ℕ} (theta : DyadicPrimeMass.Theta4)
    (height : 746 ≤ logReference n) :
    0.006807 < triangularMean (shiftWidth (logReference n)) (harmonic n) := by
  refine shifted_main_of_budgets (floor := 10.39) (ρ := 0.99639332) theta
    (by linarith only [height]) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ (ShiftedMainSensitivity.marked_sensitivity_at_746 theta height) (by norm_num) (by norm_num)
  · norm_num
    linarith only [height]
  · norm_num
    linarith only [height]

theorem shifted_main_at_1077 {n : ℕ} (theta : DyadicPrimeMass.Theta4)
    (height : 1077 ≤ height2 n) :
    0.006807 < triangularMean (shiftWidth (logReference n)) (harmonic n) := by
  apply shifted_main_at_746 theta
  have scale := mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  rw [height2_log] at scale
  linarith only [Real.log_two_gt_d9,scale]

theorem shifted_main_at_866 {n : ℕ} (theta : DyadicPrimeMass.Theta4)
    (height : 866 ≤ logReference n) :
    0.00681 < triangularMean (shiftWidth (logReference n)) (harmonic n) :=
  shifted_main_at_846 theta (by linarith only [height])

theorem shifted_main_at_900 {n : ℕ} (theta : DyadicPrimeMass.Theta4)
    (height : 900 ≤ logReference n) :
    0.00681 < triangularMean (shiftWidth (logReference n)) (harmonic n) :=
  shifted_main_at_866 theta (by linarith only [height])

theorem shifted_main_at_968 {n : ℕ} (theta : DyadicPrimeMass.Theta4)
    (height : 968 ≤ logReference n) :
    0.00681 < triangularMean (shiftWidth (logReference n)) (harmonic n) :=
  shifted_main_at_866 theta (by linarith only [height])

#print axioms shifted_main_at_846
#print axioms shifted_main_at_968
#print axioms shifted_main_at_1077

end
end OppermannP2.ShiftedMainAt968
