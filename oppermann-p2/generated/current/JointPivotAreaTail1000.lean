import JointPivotSmoothRatio1000

/-! The large area-loss cells use the same prime triangle and smooth
count, with the independently available smoothness cap. Deep short
loss cells are bounded by the density of odd rows. -/

namespace OppermannP2.JointPivotAreaTail1000

open Finset Real
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open TentTailCount (logReference cutoff)
open EulerScoreLaw (delta)
open ShiftedTailTransport (tailRowsAt)
open HeadTailPhysicalCuts (suffixMode)
open JointPivotPhysical1077 (degree suffixDegree areaLoss roundingSlope chargeSlack quotientLog)
open JointPivotPhysical1000 JointPivotPrimeMass JointPivotRowDensity1000 JointPivotSmoothRatio1000
open private width_bounds branch_constants fractional_bounds log_lower_fits read_quotient
  from JointPivotSmoothRatio1000
open private short_read_at from ShiftedTailTransport
open scoped Classical

noncomputable section

def looseLogLower (n : ℕ) (mode : Bool) (k : ℕ) : ℝ :=
  (center mode-((k:ℝ)+1)/1000-delta/(1000*log 2))*logReference n

def independentWide (mode : Bool) (k : ℕ) : ℝ :=
  (gap-center mode+((k:ℝ)+1)/1000)/suffixDegree mode

def areaBaseLog (mode : Bool) (k : ℕ) (L : ℝ) : ℝ :=
  max (minRate*L) (independentWide mode k*L)

def areaRatio (mode : Bool) (k : ℕ) : ℝ :=
  min 3 (min (quotientRate mode k/minRate) (quotientRate mode k/independentWide mode k))

def areaSlot (mode : Bool) (k : ℕ) : ℕ := ⌊32*areaRatio mode k⌋₊

private theorem loose_log_pos {n : ℕ} {mode : Bool} {k : ℕ} (small : k < shortLimit mode)
    (large : 1000*log 2 ≤ logReference n) : 0 < looseLogLower n mode k := by
  have lp : 0 < log (2:ℝ) := log_pos (by norm_num)
  have Lp : 0 < logReference n := (mul_pos (by norm_num) lp).trans_le large
  have constant : 8 ≤ center mode*1000-((k:ℝ)+1) := by
    have kLe : (k:ℝ)+1 ≤ shortLimit mode := by exact_mod_cast Nat.succ_le_of_lt small
    cases mode <;> norm_num [center,shortLimit,JointPivotUniformPhysical.center,JointPivotUniformPhysical.gap,degree,boundary] at kLe ⊢ <;> linarith only [kLe]
  have δcap : delta/log 2 < 8 := (div_lt_iff₀ lp).mpr (by norm_num [delta]; linarith only [Real.log_two_gt_d9])
  have t : 0 < center mode-((k:ℝ)+1)/1000-delta/(1000*log 2) := by
    have d : delta/(1000*log 2)=(delta/log 2)/1000 := by field_simp
    rw [d]
    linarith only [constant,δcap]
  exact mul_pos t Lp

theorem area_ratio_fits {mode : Bool} {k : ℕ} {L W : ℝ}
    (lc : 1000*log 2 ≤ L) (small : k < shortLimit mode)
    (floor : quotientRate mode k*L ≤ W) :
    17.6*log 2 ≤ areaBaseLog mode k L ∧
      (areaSlot mode k:ℝ)/32*areaBaseLog mode k L ≤ W := by
  let r := areaRatio mode k
  let α := quotientRate mode k
  let β := independentWide mode k
  have Lp : 0 < L := (show 0 < 1000*log 2 by positivity).trans_le lc
  have αp := (fractional_bounds mode small 0).1
  have βp : 0 < β := by
    unfold β independentWide
    have c := (branch_constants mode).2.2
    exact div_pos (add_pos_of_pos_of_nonneg c (by positivity)) (branch_constants mode).2.1
  have bp : 0 < minRate := by norm_num [minRate]
  have r0 : 0 ≤ r :=
    le_min (by norm_num) (le_min (div_nonneg αp.le bp.le) (div_nonneg αp.le βp.le))
  have mesh : (areaSlot mode k:ℝ)/32 ≤ r := by
    apply (div_le_iff₀ (show (0:ℝ)<32 by norm_num)).mpr
    rw [mul_comm]
    exact Nat.floor_le (mul_nonneg (by norm_num) r0)
  have lower : 17.6*log 2 ≤ areaBaseLog mode k L := by
    refine (show 17.6*log 2 ≤ minRate*L by unfold minRate; linarith only [lc]).trans
      (le_max_left _ _)
  have nn : 0 ≤ areaBaseLog mode k L := (show 0 ≤ 17.6*log 2 by positivity).trans lower
  have cb {u : ℝ} (up : 0 < u) (lim : r ≤ α/u) : r*(u*L) ≤ W := by
    calc
      _ ≤ α/u*(u*L) := mul_le_mul_of_nonneg_right lim (mul_nonneg up.le Lp.le)
      _ = α*L := by rw [←mul_assoc,div_mul_cancel₀ _ up.ne']
      _ ≤ W := floor
  refine ⟨lower,(mul_le_mul_of_nonneg_right mesh nn).trans ?_⟩
  change r*max (minRate*L) (β*L) ≤ W
  rcases le_total (β*L) (minRate*L) with h|h
  · rw [max_eq_left h]
    exact cb bp ((min_le_right _ _).trans (min_le_left _ _))
  · rw [max_eq_right h]
    exact cb βp ((min_le_right _ _).trans (min_le_right _ _))

theorem area_tail_harmonic {n : ℕ} {rows : Finset ℕ} {x : Cell}
    {terminal : ℕ → ℤ} {h : ℝ} {k l : ℕ} {mode : Bool}
    (theta : Theta4) (large : 3 ≤ cutoff n) (lc : 1000*log 2 ≤ logReference n)
    (small : k < shortLimit mode)
    (rowsSub : rows ⊆ tailRowsAt n boundary terminal x)
    (geometry : ∀ m∈rows,∃ c rest,suffixMode n c=mode ∧ NearRow n m c h x k l rest) :
    NarrowBandEnergy.harmonic rows ≤ (PivotMesh321000.profile (areaSlot mode k):ℝ)*
      sharpTriangle (degree mode) (center mode*logReference n) (looseLogLower n mode k) := by
  let T := exp (areaBaseLog mode k (logReference n))
  let C := (PivotMesh321000.profile (areaSlot mode k):ℝ)
  have C0 : 0 ≤ C := PivotMesh321000.profile_nonneg _
  obtain ⟨ell4,ellA⟩ := log_lower_fits small (l := l) lc
  have narrow : NarrowBandEnergy.harmonic rows ≤ C*
      sharpTriangle (degree mode) (center mode*logReference n) (logLower n mode k l) := by
    refine near_harmonic_of_profile theta large C0 rowsSub geometry ell4 ellA
      (bins := 32) (j := areaSlot mode k) (lower := 17.6*log 2) (fun _ => T) ?_ ?_ ?_
    · intro z hz active
      obtain ⟨d,hd⟩ := active
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hd
      obtain ⟨hm,hpair⟩ := mem_filter.mp hm
      obtain ⟨c,rest,style,rowGeom⟩ := geometry m hm
      obtain ⟨hp,hq⟩ := mem_sigma.mp hz
      have eq := read_quotient (x := x) hpair (prime_log_region hp).1.pos (prime_log_region hq).1.pos
      have low : quotientRate mode k*logReference n ≤ log ((2:ℝ)^x.2/factorProduct z) := by
        rw [eq]
        simpa only [quotientRate,style] using rowGeom.quotientFloor
      have fit := area_ratio_fits lc small low
      simpa only [T,log_exp,exp_pos,true_and,Nat.cast_ofNat] using fit
    · intro m hm c rest style rowGeom q hq
      have L0 : 0 ≤ logReference n := (show 0 ≤ 1000*log 2 by positivity).trans lc
      have σp := (branch_constants mode).2.1
      have i := rowGeom.smoothIndependent q hq
      rw [style] at i
      unfold T areaBaseLog
      rw [log_exp]
      apply le_max_of_le_right
      rw [independentWide,div_mul_eq_mul_div]
      apply (le_div_iff₀ σp).mpr
      rw [mul_comm]
      exact i.trans (mul_le_mul_of_nonneg_right
        (add_le_add_right (width_bounds k l).2 (gap-center mode)) L0)
    · intro U up ulog
      apply PivotMesh321000.box_count up ulog
      intro p hp
      obtain ⟨pMem,odd⟩ := mem_filter.mp hp
      obtain ⟨prime,_,upper⟩ := prime_log_region pMem
      exact ⟨prime,odd,((log_le_iff_le_exp (Nat.cast_pos.mpr prime.pos)).mp upper).trans_eq (exp_log up)⟩
  have loMono : looseLogLower n mode k ≤ logLower n mode k l := by
    have L0 : 0 ≤ logReference n := (show 0 ≤ 1000*log 2 by positivity).trans lc
    unfold looseLogLower logLower
    exact mul_le_mul_of_nonneg_right (by linarith only [(width_bounds k l).2]) L0
  exact narrow.trans (mul_le_mul_of_nonneg_left
    (sharp_triangle_antitone_lower (branch_constants mode).1.le (loose_log_pos small lc) loMono ellA) C0)

/-- In a dyadic short box of length at least two, the odd rows have
normalized harmonic mass at most a half, even without retained tests. -/
theorem odd_harmonic_half {n : ℕ} {rows : Finset ℕ} {x : Cell} {terminal : ℕ → ℤ}
    (large : 3 ≤ cutoff n) (rowsSub : rows ⊆ tailRowsAt n boundary terminal x)
    (jPos : 0 < x.2) : NarrowBandEnergy.harmonic rows ≤ 1/2 := by
  let J : ℕ := 2^(x.2-1)
  let N : ℕ := 2^x.2
  have nJ : N=2*J := by
    have e : x.2=x.2-1+1 := by omega
    simpa only [N,J,pow_succ,Nat.mul_comm] using congrArg (fun k => (2:ℕ)^k) e
  have box (m : ℕ) (hm : m∈rows) : N ≤ m ∧ m < 2*N ∧ Odd m := by
    obtain ⟨_,b,o,_⟩ := short_read_at large (rowsSub hm)
    exact ⟨(mem_Ico.mp b).1,(mem_Ico.mp b).2,o⟩
  have inject : Set.InjOn (fun m : ℕ => m/2) rows := by
    intro m hm q hq he
    have om := (box m hm).2.2
    have oq := (box q hq).2.2
    obtain ⟨i,hi⟩ := om
    obtain ⟨j,hj⟩ := oq
    dsimp only at he
    omega
  have span : rows.image (fun m : ℕ => m/2) ⊆ Ico J (2*J) := by
    intro d hd
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hd
    obtain ⟨lo,hi,_⟩ := box m hm
    rw [nJ] at lo hi
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have card := card_le_card span
  rw [card_image_of_injOn inject,Nat.card_Ico] at card
  have cap : rows.card ≤ J := by omega
  have np : (0:ℝ)<N := Nat.cast_pos.mpr (by unfold N; positivity)
  refine (short_harmonic_le_card np (fun m hm => Nat.cast_le.mpr (box m hm).1)).trans ?_
  exact (div_le_iff₀ np).mpr (by
    rw [nJ,Nat.cast_mul,Nat.cast_ofNat]
    have c : (rows.card:ℝ) ≤ J := Nat.cast_le.mpr cap
    linarith only [c])

#print axioms area_ratio_fits
#print axioms area_tail_harmonic
#print axioms odd_harmonic_half

end
end OppermannP2.JointPivotAreaTail1000
