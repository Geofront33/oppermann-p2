import JointPivotRowDensity1000
import PivotMesh321000

/-! Use the same ratio of the actual quotient log and its two smoothness
caps over the entire ray. The larger of the two guaranteed ratios fixes
one row of the smooth-count recurrence. -/

namespace OppermannP2.JointPivotSmoothRatio1000

open Finset Real
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open TentTailCount (logReference cutoff)
open EulerScoreLaw (delta)
open ShiftedTailTransport (headPrime pivotPrime tailRowsAt)
open HeadTailPhysicalCuts (suffixMode)
open JointPivotPhysical1077 (degree suffixDegree areaLoss roundingSlope chargeSlack quotientLog)
open JointPivotPhysical1000 JointPivotPrimeMass JointPivotRowDensity1000
open scoped Classical

noncomputable section

def shortLimit (mode : Bool) : ℕ := if mode then 24 else 42
def minRate : ℝ := 0.0176
def quotientRate (mode : Bool) (k : ℕ) : ℝ :=
  degree mode*(center mode-((k:ℝ)+1)/1000)
def independentRate (mode : Bool) (k l : ℕ) : ℝ :=
  (gap-center mode+frozenWidth k l)/suffixDegree mode
def jointLog (mode : Bool) (l : ℕ) (W : ℝ) : ℝ :=
  (1.000456*(W+log 2)+((l:ℝ)+1)*log 2)/suffixDegree mode
def jointRate (mode : Bool) (k l : ℕ) : ℝ :=
  (1.000456*(quotientRate mode k+1/1000)+((l:ℝ)+1)/1000)/suffixDegree mode
def availableLog (mode : Bool) (k l : ℕ) (L W : ℝ) : ℝ :=
  max (minRate*L) (min (independentRate mode k l*L) (jointLog mode l W))
def smoothRatio (mode : Bool) (k l : ℕ) : ℝ :=
  min 3 (min (quotientRate mode k/minRate)
    (max (quotientRate mode k/independentRate mode k l) (quotientRate mode k/jointRate mode k l)))
def meshSlot (mode : Bool) (k l : ℕ) : ℕ := ⌊32*smoothRatio mode k l⌋₊

private theorem branch_constants (mode : Bool) :
    0 < degree mode ∧ 0 < suffixDegree mode ∧ 0 < gap-center mode := by
  cases mode <;> norm_num [degree,suffixDegree,center,gap,JointPivotUniformPhysical.center,JointPivotUniformPhysical.gap,boundary]

private theorem width_bounds (k l : ℕ) :
    0 ≤ frozenWidth k l ∧ frozenWidth k l ≤ ((k:ℝ)+1)/1000 := by
  unfold frozenWidth JointPivotUniformPhysical.frozenWidth
  have m0 : (0:ℝ) ≤ max 0 ((l:ℝ)-2-roundingSlope*1000) := le_max_left _ _
  refine ⟨(by norm_num [roundingSlope] : 0 ≤ roundingSlope).trans (le_max_left _ _),max_le ?_ ?_⟩
  · have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    unfold roundingSlope
    linarith only [k0]
  · exact div_le_div_of_nonneg_right (sub_le_self _ m0) (by norm_num)

private theorem fractional_bounds (mode : Bool) {k : ℕ} (small : k < shortLimit mode) (l : ℕ) :
    0 < quotientRate mode k ∧ 0 < independentRate mode k l ∧ 0 < jointRate mode k l := by
  have base : 0 < center mode-((k:ℝ)+1)/1000 := by
    have kLe : (k:ℝ)+1 ≤ shortLimit mode := by exact_mod_cast Nat.succ_le_of_lt small
    cases mode <;> norm_num [shortLimit,center,JointPivotUniformPhysical.center,JointPivotUniformPhysical.gap,degree,boundary] at kLe ⊢ <;> linarith only [kLe]
  obtain ⟨d,s,c⟩ := branch_constants mode
  have w : 0 < quotientRate mode k := mul_pos d base
  refine ⟨w,div_pos (add_pos_of_pos_of_nonneg c (width_bounds k l).1) s,?_⟩
  unfold jointRate
  exact div_pos (add_pos_of_pos_of_nonneg
    (mul_pos (by norm_num) (by linarith only [w])) (by positivity)) s

private theorem log_lower_fits {n : ℕ} {mode : Bool} {k l : ℕ} (small : k < shortLimit mode)
    (large : 1000*log 2 ≤ logReference n) :
    4 ≤ logLower n mode k l ∧ logLower n mode k l ≤ center mode*logReference n := by
  have lp : 0 < log (2:ℝ) := log_pos (by norm_num)
  have Lp : 0 < logReference n := (mul_pos (by norm_num) lp).trans_le large
  have w := width_bounds k l
  have constant : 8 ≤ center mode*1000-((k:ℝ)+1) := by
    have kLe : (k:ℝ)+1 ≤ shortLimit mode := by exact_mod_cast Nat.succ_le_of_lt small
    cases mode <;> norm_num [center,shortLimit,JointPivotUniformPhysical.center,JointPivotUniformPhysical.gap,degree,boundary] at kLe ⊢ <;> linarith only [kLe]
  have δ0 : 0 ≤ delta := by norm_num [delta]
  have d : 0 ≤ delta/(1000*log 2) := by positivity
  have frac : (8*log 2-delta)/(1000*log 2) ≤
      center mode-frozenWidth k l-delta/(1000*log 2) := by
    apply (div_le_iff₀ (mul_pos (by norm_num) lp)).mpr
    rw [sub_mul,div_mul_cancel₀ _ (by positivity),←mul_assoc]
    have extra := (le_div_iff₀ (show (0:ℝ) < 1000 by norm_num)).mp w.2
    nlinarith only [mul_le_mul_of_nonneg_right extra lp.le,
      mul_le_mul_of_nonneg_right constant lp.le]
  have base : 4 ≤ 8*log 2-delta := by norm_num [delta]; linarith only [Real.log_two_gt_d9]
  have r0 : 0 ≤ (8*log 2-delta)/(1000*log 2) :=
    div_nonneg (by linarith only [base]) (by positivity)
  unfold logLower
  refine ⟨?_,mul_le_mul_of_nonneg_right (by linarith only [w.1,d]) Lp.le⟩
  calc
    _ ≤ 8*log 2-delta := base
    _ = (8*log 2-delta)/(1000*log 2)*(1000*log 2) :=
      (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ (center mode-frozenWidth k l-delta/(1000*log 2))*logReference n :=
      (mul_le_mul_of_nonneg_left large r0).trans (mul_le_mul_of_nonneg_right frac Lp.le)

theorem ratio_fits {mode : Bool} {k l : ℕ} {L W : ℝ}
    (lc : 1000*log 2 ≤ L) (small : k < shortLimit mode)
    (floor : quotientRate mode k*L ≤ W) :
    17.6*log 2 ≤ availableLog mode k l L W ∧
      (meshSlot mode k l:ℝ)/32*availableLog mode k l L W ≤ W := by
  let r := smoothRatio mode k l
  let α := quotientRate mode k
  let β := independentRate mode k l
  let γ := jointRate mode k l
  let σ := suffixDegree mode
  let base := availableLog mode k l L W
  have lp : 0 < log (2:ℝ) := log_pos (by norm_num)
  have L0 : 0 < L := (mul_pos (by norm_num) lp).trans_le lc
  have ⟨αp,βp,γp⟩ := fractional_bounds mode small l
  have σp := (branch_constants mode).2.1
  have baseLower : 17.6*log 2 ≤ base := by
    exact (show 17.6*log 2 ≤ minRate*L by
      unfold minRate
      linarith only [lc]).trans (le_max_left _ _)
  have base0 : 0 ≤ base := (show (0:ℝ) ≤ 17.6*log 2 by positivity).trans baseLower
  have r0 : 0 ≤ r := by
    unfold r smoothRatio
    exact le_min (by norm_num) (le_min (div_nonneg αp.le (by norm_num [minRate]))
      ((div_nonneg αp.le βp.le).trans (le_max_left _ _)))
  have mesh : (meshSlot mode k l:ℝ)/32 ≤ r := by
    apply (div_le_iff₀ (show (0:ℝ)<32 by norm_num)).mpr
    rw [mul_comm]
    exact Nat.floor_le (mul_nonneg (by norm_num) r0)
  have minCap : r*(minRate*L) ≤ W := by
    have h : r ≤ α/minRate := (min_le_right _ _).trans (min_le_left _ _)
    calc
      _ ≤ (α/minRate)*(minRate*L) :=
        mul_le_mul_of_nonneg_right h (mul_nonneg (by norm_num [minRate]) L0.le)
      _ = α*L := by unfold minRate; ring
      _ ≤ W := floor
  have independent : (α/β)*(β*L) ≤ W := by
    rw [←mul_assoc,div_mul_cancel₀ _ βp.ne']
    exact floor
  have joint : (α/γ)*jointLog mode l W ≤ W := by
    have w0 : α*(1000*log 2) ≤ W :=
      (mul_le_mul_of_nonneg_left lc αp.le).trans floor
    have c0 : (0:ℝ) ≤ (1.000456+(l:ℝ)+1)/1000 := by positivity
    have d := mul_le_mul_of_nonneg_right w0 c0
    have c : α*(1.000456*(W+log 2)+((l:ℝ)+1)*log 2) ≤
        W*(1.000456*(α+1/1000)+((l:ℝ)+1)/1000) := by nlinarith only [d]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ γp).mpr
    unfold jointLog
    change α*((1.000456*(W+log 2)+((l:ℝ)+1)*log 2)/σ) ≤
      W*((1.000456*(α+1/1000)+((l:ℝ)+1)/1000)/σ)
    simp_rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right c σp.le
  have rootCap : r*min (β*L) (jointLog mode l W) ≤ W := by
    have h : r ≤ max (α/β) (α/γ) := (min_le_right _ _).trans (min_le_right _ _)
    rcases le_total (α/β) (α/γ) with top|top
    · rw [max_eq_right top] at h
      have j0 : 0 ≤ jointLog mode l W := by
        have W0 := (mul_pos αp L0).le.trans floor
        unfold jointLog
        positivity
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) r0).trans
        ((mul_le_mul_of_nonneg_right h j0).trans joint)
    · rw [max_eq_left top] at h
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) r0).trans
        ((mul_le_mul_of_nonneg_right h (mul_nonneg βp.le L0.le)).trans independent)
  refine ⟨baseLower,(mul_le_mul_of_nonneg_right mesh base0).trans ?_⟩
  change r*max (minRate*L) (min (β*L) (jointLog mode l W)) ≤ W
  rcases le_total (min (β*L) (jointLog mode l W)) (minRate*L) with left|right
  · rwa [max_eq_left left]
  · rwa [max_eq_right right]

private theorem read_quotient {m : ℕ} {x : Cell} {z : Σ _ : ℕ, ℕ}
    (hz : chosenPair m=z) (pp : 0 < z.1) (pq : 0 < z.2) :
    log ((2:ℝ)^x.2/factorProduct z)=quotientLog m x := by
  subst z
  have p : 0 < (pivotPrime m:ℝ) := Nat.cast_pos.mpr pp
  have q : 0 < (headPrime m:ℝ) := Nat.cast_pos.mpr pq
  unfold factorProduct chosenPair quotientLog
  rw [Nat.cast_mul,log_div (by positivity) (mul_ne_zero p.ne' q.ne'),
    log_mul p.ne' q.ne',log_pow]
  ring

theorem near_harmonic {n : ℕ} {rows : Finset ℕ} {x : Cell}
    {terminal : ℕ → ℤ} {h : ℝ} {k l : ℕ} {mode : Bool}
    (theta : Theta4) (large : 3 ≤ cutoff n) (lc : 1000*log 2 ≤ logReference n)
    (small : k < shortLimit mode)
    (rowsSub : rows ⊆ tailRowsAt n boundary terminal x)
    (geometry : ∀ m∈rows,∃ c rest,suffixMode n c=mode ∧ NearRow n m c h x k l rest) :
    NarrowBandEnergy.harmonic rows ≤ (PivotMesh321000.profile (meshSlot mode k l):ℝ)*
      sharpTriangle (degree mode) (center mode*logReference n) (logLower n mode k l) := by
  let W (z : Σ _ : ℕ, ℕ) := log ((2:ℝ)^x.2/factorProduct z)
  let T (z : Σ _ : ℕ, ℕ) := exp (availableLog mode k l (logReference n) (W z))
  obtain ⟨ell4,ellA⟩ := log_lower_fits small (l := l) lc
  refine near_harmonic_of_profile theta large (PivotMesh321000.profile_nonneg _) rowsSub geometry
    ell4 ellA (bins := 32) (j := meshSlot mode k l) (lower := 17.6*log 2) T ?_ ?_ ?_
  · intro z hz active
    obtain ⟨d,hd⟩ := active
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hd
    obtain ⟨hm,hpair⟩ := mem_filter.mp hm
    obtain ⟨c,rest,style,rowGeom⟩ := geometry m hm
    obtain ⟨hp,hq⟩ := mem_sigma.mp hz
    have eq := read_quotient (x := x) hpair (prime_log_region hp).1.pos (prime_log_region hq).1.pos
    have low : quotientRate mode k*logReference n ≤ W z := by
      unfold W
      rw [eq]
      simpa only [quotientRate,style] using rowGeom.quotientFloor
    have fit := ratio_fits (l := l) lc small low
    simpa only [T,W,log_exp,exp_pos,true_and,Nat.cast_ofNat] using fit
  · intro m hm c rest style rowGeom q hq
    have p := (mem_sigma.mp (chosen_pair_support rowGeom)).1
    have q' := (mem_sigma.mp (chosen_pair_support rowGeom)).2
    have eq := read_quotient (x := x) rfl (prime_log_region p).1.pos (prime_log_region q').1.pos
    have σp := (branch_constants mode).2.1
    have j := rowGeom.smoothJoint q hq
    have i := rowGeom.smoothIndependent q hq
    rw [style] at j i
    unfold T
    rw [log_exp]
    apply le_max_of_le_right
    apply le_min
    · rw [independentRate,div_mul_eq_mul_div]
      exact (le_div_iff₀ σp).mpr (by rwa [mul_comm])
    · simp only [W,eq,jointLog]
      exact (le_div_iff₀ σp).mpr (by rwa [mul_comm])
  · intro U up ulog
    apply PivotMesh321000.box_count up ulog
    intro p hp
    obtain ⟨pMem,odd⟩ := mem_filter.mp hp
    obtain ⟨prime,_,upper⟩ := prime_log_region pMem
    exact ⟨prime,odd,(log_le_iff_le_exp (Nat.cast_pos.mpr prime.pos)).mp upper |>.trans_eq (exp_log up)⟩

#print axioms ratio_fits
#print axioms near_harmonic

end
end OppermannP2.JointPivotSmoothRatio1000
