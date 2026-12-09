import JointPivotHarmonicRows
import PivotHarmonicMesh32

/-! Fit the physical suffix cutoff into the reciprocal profile. The
two available caps are kept together through the quotient scale. -/

namespace OppermannP2.JointPivotHarmonicRatio

open Finset Real
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open TentTailCount (logReference cutoff)
open ShiftedTailTransport (tailRowsAt headPrime pivotPrime)
open HeadTailPhysicalCuts (suffixMode)
open EulerScoreLaw (delta)
open HeadTailPairDensity (primeBand)
open JointPivotPhysical1077 (degree suffixDegree roundingSlope quotientLog)
open JointPivotUniformPhysical (NearRow center gap frozenWidth)
open JointPivotRowDensity1000 (factorProduct chosenPair residualFamily)
open JointPivotPrimeMass
open JointPivotHarmonicRows
open private chosen_pair_at from JointPivotHarmonicRows
open scoped Classical

noncomputable section

abbrev rate : ℝ := 0.0176

def quotientRate (b anchor : ℝ) (mode : Bool) (k : ℕ) : ℝ :=
  degree mode*(center b mode-((k : ℝ)+1)/anchor)

def independentRate (b anchor : ℝ) (mode : Bool) (k l : ℕ) : ℝ :=
  (gap b-center b mode+frozenWidth anchor k l)/suffixDegree mode

def jointLog (mode : Bool) (l : ℕ) (W : ℝ) : ℝ :=
  (1.000456*(W+log 2)+((l : ℝ)+1)*log 2)/suffixDegree mode

def jointRate (b anchor : ℝ) (mode : Bool) (k l : ℕ) : ℝ :=
  (1.000456*(quotientRate b anchor mode k+1/anchor)+((l : ℝ)+1)/anchor)/suffixDegree mode

def availableLog (b anchor : ℝ) (mode : Bool) (k l : ℕ) (L W : ℝ) : ℝ :=
  max (rate*L) (min (independentRate b anchor mode k l*L) (jointLog mode l W))

def meshRatio (b anchor : ℝ) (mode : Bool) (k l : ℕ) : ℝ :=
  let α := quotientRate b anchor mode k
  min 3 (min (α/rate) (max (α/independentRate b anchor mode k l)
    (α/jointRate b anchor mode k l)))

def slot (b anchor : ℝ) (mode : Bool) (k l : ℕ) : ℕ := ⌊32*meshRatio b anchor mode k l⌋₊

private theorem branch (mode : Bool) : 0 < degree mode ∧ 0 < suffixDegree mode := by
  cases mode <;> norm_num [degree,suffixDegree]

private theorem read_quotient {m : ℕ} {x : Cell} {z : Σ _ : ℕ, ℕ}
    (hz : chosenPair m=z) (pp : 0 < z.1) (pq : 0 < z.2) :
    log ((2 : ℝ)^x.2/factorProduct z)=quotientLog m x := by
  subst z
  have p : 0 < (pivotPrime m : ℝ) := Nat.cast_pos.mpr pp
  have q : 0 < (headPrime m : ℝ) := Nat.cast_pos.mpr pq
  unfold factorProduct chosenPair quotientLog
  rw [Nat.cast_mul,log_div (by positivity) (mul_ne_zero p.ne' q.ne'),log_mul p.ne' q.ne',log_pow]
  ring

theorem width_bounds {anchor : ℝ} (ap : 0 < anchor) (round : roundingSlope*anchor ≤ 1) (k l : ℕ) :
    0 ≤ frozenWidth anchor k l ∧ frozenWidth anchor k l ≤ ((k : ℝ)+1)/anchor := by
  have s : 0 ≤ roundingSlope := by norm_num [roundingSlope]
  unfold frozenWidth
  refine ⟨s.trans (le_max_left _ _),max_le ?_ ?_⟩
  · apply (le_div_iff₀ ap).mpr
    linarith only [round,Nat.cast_nonneg (α := ℝ) k]
  · exact div_le_div_of_nonneg_right (sub_le_self _ (le_max_left _ _)) ap.le

theorem log_lower_fits {b anchor L : ℝ} {k l : ℕ} {mode : Bool}
    (A : 980 ≤ anchor) (lc : anchor*log (2 : ℝ) ≤ L)
    (round : roundingSlope*anchor ≤ 1) (room : 8 ≤ center b mode*anchor-((k : ℝ)+1)) :
    4 ≤ (center b mode-frozenWidth anchor k l-delta/(anchor*log 2))*L ∧
      (center b mode-frozenWidth anchor k l-delta/(anchor*log 2))*L ≤ center b mode*L := by
  have ap : 0 < anchor := (by norm_num : (0 : ℝ) < 980).trans_le A
  have lp : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have Lp : 0 < L := (mul_pos ap lp).trans_le lc
  have w := width_bounds ap round k l
  have d0 : 0 ≤ delta := by norm_num [delta]
  have d : 0 ≤ delta/(anchor*log 2) := by positivity
  have frac : (8*log 2-delta)/(anchor*log 2) ≤
      center b mode-frozenWidth anchor k l-delta/(anchor*log 2) := by
    apply (div_le_iff₀ (mul_pos ap lp)).mpr
    rw [sub_mul,div_mul_cancel₀ _ (by positivity),←mul_assoc]
    have extra := (le_div_iff₀ ap).mp w.2
    nlinarith only [mul_le_mul_of_nonneg_right extra lp.le,mul_le_mul_of_nonneg_right room lp.le]
  have pay : 4 ≤ 8*log 2-delta := by norm_num [delta]; linarith only [Real.log_two_gt_d9]
  have res0 : 0 ≤ (8*log 2-delta)/(anchor*log 2) := div_nonneg (by linarith only [pay]) (by positivity)
  refine ⟨?_,mul_le_mul_of_nonneg_right (by linarith only [w.1,d]) Lp.le⟩
  calc
    _ ≤ 8*log 2-delta := pay
    _ = (8*log 2-delta)/(anchor*log 2)*(anchor*log 2) := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left lc res0).trans (mul_le_mul_of_nonneg_right frac Lp.le)

private theorem ratio_fits {b anchor L W : ℝ} {mode : Bool} {k l : ℕ}
    (A : 980 ≤ anchor) (lc : anchor*log (2 : ℝ) ≤ L)
    (bg : b < 0.55) (round : roundingSlope*anchor ≤ 1)
    (room : 8 ≤ center b mode*anchor-((k : ℝ)+1))
    (floor : quotientRate b anchor mode k*L ≤ W) :
    17.248*log 2 ≤ availableLog b anchor mode k l L W ∧
      (slot b anchor mode k l : ℝ)/32*availableLog b anchor mode k l L W ≤ W := by
  let r := meshRatio b anchor mode k l
  let α := quotientRate b anchor mode k
  let β := independentRate b anchor mode k l
  let γ := jointRate b anchor mode k l
  let σ := suffixDegree mode
  let base := availableLog b anchor mode k l L W
  have ap : 0 < anchor := (by norm_num : (0 : ℝ) < 980).trans_le A
  have lp : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have Lp : 0 < L := (mul_pos ap lp).trans_le lc
  have σp := (branch mode).2
  have αp : 0 < α := by
    unfold α quotientRate
    have t := (div_lt_iff₀ ap).2 (show (k : ℝ)+1 < center b mode*anchor by linarith only [room])
    exact mul_pos (branch mode).1 (sub_pos.mpr t)
  have βp : 0 < β := by
    have gc : 0 < gap b-center b mode := by
      cases mode <;> norm_num [gap,center,degree] <;> linarith only [bg]
    exact div_pos (add_pos_of_pos_of_nonneg gc (width_bounds ap round k l).1) σp
  have γp : 0 < γ := by
    unfold γ jointRate
    exact div_pos (add_pos_of_pos_of_nonneg
      (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg αp (by positivity))) (by positivity)) σp
  have baseLower : 17.248*log 2 ≤ base := by
    have v := (mul_le_mul_of_nonneg_right A lp.le).trans lc
    exact (show 17.248*log 2 ≤ rate*L by linarith only [v]).trans (le_max_left _ _)
  have base0 : 0 ≤ base := (by positivity : (0 : ℝ) ≤ 17.248*log 2).trans baseLower
  have r0 : 0 ≤ r := by
    unfold r meshRatio
    exact le_min (by norm_num) (le_min (div_nonneg αp.le (by norm_num))
      ((div_nonneg αp.le βp.le).trans (le_max_left _ _)))
  have rcap : (slot b anchor mode k l : ℝ)/32 ≤ r := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 32)).mpr
    rw [mul_comm]
    exact Nat.floor_le (mul_nonneg (by norm_num) r0)
  have smallCap : r*(rate*L) ≤ W := calc
    _ ≤ (α/rate)*(rate*L) := mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)
    _ = α*L := by ring
    _ ≤ W := floor
  have indCap : (α/β)*(β*L) ≤ W := by
    rw [←mul_assoc,div_mul_cancel₀ _ βp.ne']
    exact floor
  have jointCap : (α/γ)*jointLog mode l W ≤ W := by
    have w := (mul_le_mul_of_nonneg_left lc αp.le).trans floor
    have σ0 : (0 : ℝ) ≤ (1.000456+(l : ℝ)+1)/anchor := by positivity
    have d := mul_le_mul_of_nonneg_right w σ0
    have c : α*(1.000456*(W+log 2)+((l : ℝ)+1)*log 2) ≤
        W*(1.000456*(α+1/anchor)+((l : ℝ)+1)/anchor) := by
      have rel : α*(anchor*log 2)*((1.000456+(l : ℝ)+1)/anchor) =
          α*log 2*(1.000456+(l : ℝ)+1) := by field_simp
      rw [rel] at d
      calc
        _ = (1.000456*α)*W+α*log 2*(1.000456+(l : ℝ)+1) := by ring
        _ ≤ (1.000456*α)*W+W*((1.000456+(l : ℝ)+1)/anchor) := add_le_add_right d _
        _ = _ := by ring
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ γp).mpr
    unfold γ jointRate jointLog
    simp_rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right c σp.le
  have mixedCap : r*min (β*L) (jointLog mode l W) ≤ W := by
    have h : r ≤ max (α/β) (α/γ) := (min_le_right _ _).trans (min_le_right _ _)
    rcases le_total (α/β) (α/γ) with t | t
    · rw [max_eq_right t] at h
      have W0 := (mul_pos αp Lp).le.trans floor
      have j0 : 0 ≤ jointLog mode l W := div_nonneg (by positivity) σp.le
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) r0).trans
        ((mul_le_mul_of_nonneg_right h j0).trans jointCap)
    · rw [max_eq_left t] at h
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) r0).trans
        ((mul_le_mul_of_nonneg_right h (mul_nonneg βp.le Lp.le)).trans indCap)
  refine ⟨baseLower,(mul_le_mul_of_nonneg_right rcap base0).trans ?_⟩
  change r*max (rate*L) (min (β*L) (jointLog mode l W)) ≤ W
  rw [mul_max_of_nonneg _ _ r0]
  exact max_le smallCap mixedCap

theorem near_harmonic {n : ℕ} {rows : Finset ℕ} {x : Cell}
    {terminal : ℕ → ℤ} {b anchor h : ℝ} {k l : ℕ} {mode : Bool}
    (theta : Theta4) (large : 3 ≤ cutoff n)
    (A : 980 ≤ anchor) (lc : anchor*log (2 : ℝ) ≤ logReference n)
    (bg : b < 0.55) (round : roundingSlope*anchor ≤ 1)
    (room : 8 ≤ center b mode*anchor-((k : ℝ)+1))
    (rowsSub : rows ⊆ tailRowsAt n b terminal x)
    (geometry : ∀ m∈rows,∃ c rest,suffixMode n c=mode ∧ NearRow n m c b anchor h x k l rest) :
    NarrowBandEnergy.harmonic rows ≤ (PivotHarmonicMesh32.profile (slot b anchor mode k l) : ℝ)*
      sharpTriangle (degree mode) (center b mode*logReference n) (logLowerAt b anchor n mode k l) := by
  let W (z : Σ _ : ℕ, ℕ) := log ((2 : ℝ)^x.2/factorProduct z)
  let T (z : Σ _ : ℕ, ℕ) := exp (availableLog b anchor mode k l (logReference n) (W z))
  obtain ⟨ell4,ellA⟩ := log_lower_fits (l := l) A lc round room
  refine near_harmonic_at theta large (PivotHarmonicMesh32.profile_nonneg _) rowsSub geometry
    ell4 ellA (bins := 32) (j := slot b anchor mode k l) (lower := 17.248*log 2) T ?_ ?_ ?_
  · intro z hz active
    obtain ⟨d,hd⟩ := active
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hd
    obtain ⟨hm,hpair⟩ := mem_filter.mp hm
    obtain ⟨c,rest,style,rowGeom⟩ := geometry m hm
    obtain ⟨hp,hq⟩ := mem_sigma.mp hz
    have eq := read_quotient (x := x) hpair (prime_log_region hp).1.pos (prime_log_region hq).1.pos
    have low : quotientRate b anchor mode k*logReference n ≤ W z := by
      unfold W
      rw [eq]
      simpa only [quotientRate,style] using rowGeom.quotientFloor
    have fit := ratio_fits (l := l) A lc bg round room low
    simpa only [T,W,log_exp,exp_pos,true_and,Nat.cast_ofNat] using fit
  · intro m hm c rest style rowGeom q hq
    obtain ⟨p,q'⟩ := mem_sigma.mp (chosen_pair_at rowGeom)
    have eq := read_quotient (x := x) rfl (prime_log_region p).1.pos (prime_log_region q').1.pos
    have σp := (branch mode).2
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
    apply PivotHarmonicMesh32.harmonic_box up ulog
    intro p hp
    obtain ⟨pMem,odd⟩ := mem_filter.mp hp
    obtain ⟨prime,_,upper⟩ := prime_log_region pMem
    exact ⟨prime,odd,(log_le_iff_le_exp (Nat.cast_pos.mpr prime.pos)).mp upper |>.trans_eq (exp_log up)⟩

def looseLower (b anchor : ℝ) (n : ℕ) (mode : Bool) (k : ℕ) : ℝ :=
  (center b mode-((k : ℝ)+1)/anchor-delta/(anchor*log 2))*logReference n

def looseCap (b anchor : ℝ) (mode : Bool) (k : ℕ) : ℝ :=
  max rate ((gap b-center b mode+((k : ℝ)+1)/anchor)/suffixDegree mode)

def looseSlot (b anchor : ℝ) (mode : Bool) (k : ℕ) : ℕ :=
  ⌊32*min 3 (quotientRate b anchor mode k/looseCap b anchor mode k)⌋₊

/-- For the area tail, it suffices to keep the independent smooth cap.
Both the harmonic recurrence and the actual short rows are unchanged. -/
theorem area_harmonic {n : ℕ} {rows : Finset ℕ} {x : Cell}
    {terminal : ℕ → ℤ} {b anchor h : ℝ} {k l : ℕ} {mode : Bool}
    (theta : Theta4) (large : 3 ≤ cutoff n)
    (A : 980 ≤ anchor) (lc : anchor*log (2 : ℝ) ≤ logReference n)
    (round : roundingSlope*anchor ≤ 1)
    (room : 8 ≤ center b mode*anchor-((k : ℝ)+1))
    (rowsSub : rows ⊆ tailRowsAt n b terminal x)
    (geometry : ∀ m∈rows,∃ c rest,suffixMode n c=mode ∧ NearRow n m c b anchor h x k l rest) :
    NarrowBandEnergy.harmonic rows ≤ (PivotHarmonicMesh32.profile (looseSlot b anchor mode k) : ℝ)*
      sharpTriangle (degree mode) (center b mode*logReference n) (looseLower b anchor n mode k) := by
  let L := logReference n
  let α := quotientRate b anchor mode k
  let t := looseCap b anchor mode k
  let v := (PivotHarmonicMesh32.profile (looseSlot b anchor mode k) : ℝ)
  let T := exp (t*L)
  have ap : 0 < anchor := (by norm_num : (0 : ℝ) < 980).trans_le A
  have lp : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have Lp : 0 < L := (mul_pos ap lp).trans_le lc
  have tp : 0 < t := (by norm_num : (0 : ℝ) < rate).trans_le (le_max_left _ _)
  have αp : 0 < α := by
    unfold α quotientRate
    have h := (div_lt_iff₀ ap).2 (show (k : ℝ)+1 < center b mode*anchor by linarith only [room])
    exact mul_pos (branch mode).1 (sub_pos.mpr h)
  have loCut : 17.248*log 2 ≤ t*L := by
    have q := (mul_le_mul_of_nonneg_right A lp.le).trans lc
    have r : 17.248*log 2 ≤ rate*L := by exact (by linarith only [q])
    exact r.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) Lp.le)
  have slotFit : (looseSlot b anchor mode k : ℝ)/32 ≤ α/t := by
    let r := min 3 (α/t)
    have r0 : 0 ≤ r := le_min (by norm_num) (div_nonneg αp.le tp.le)
    have f : (looseSlot b anchor mode k : ℝ) ≤ 32*r := Nat.floor_le (by positivity)
    linarith only [f,(min_le_right (3 : ℝ) (α/t))]
  have geom (z : Σ _ : ℕ, ℕ) (hz : z ∈ rowScopeAt b anchor n mode k l) :
      (residualFamily rows z).Nonempty → 0 < T ∧ 17.248*log 2 ≤ log T ∧
        (looseSlot b anchor mode k : ℝ)/32*log T ≤ log ((2 : ℝ)^x.2/factorProduct z) := by
    rintro ⟨d,hd⟩
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hd
    obtain ⟨hm,hpair⟩ := mem_filter.mp hm
    obtain ⟨c,rest,style,rowGeom⟩ := geometry m hm
    obtain ⟨hp,hq⟩ := mem_sigma.mp hz
    have eq := read_quotient (x := x) hpair (prime_log_region hp).1.pos (prime_log_region hq).1.pos
    have low := rowGeom.quotientFloor
    rw [style] at low
    change α*L ≤ quotientLog m x at low
    refine ⟨exp_pos _,?_,?_⟩
    · rwa [log_exp]
    · rw [log_exp,eq]
      calc
        _ ≤ α/t*(t*L) := mul_le_mul_of_nonneg_right slotFit (mul_nonneg tp.le Lp.le)
        _ = α*L := by rw [←mul_assoc,div_mul_cancel₀ _ tp.ne']
        _ ≤ _ := low
  have smooth (m : ℕ) (_ : m ∈ rows) (c : ℕ) (rest : List ℕ) (style : suffixMode n c=mode)
      (rowGeom : NearRow n m c b anchor h x k l rest) (q : ℕ) (hq : q ∈ rest) :
      log (q : ℝ) ≤ log T := by
    have i := rowGeom.smoothIndependent q hq
    rw [style] at i
    have strip := (width_bounds ap round k l).2
    rw [log_exp]
    refine (show log (q : ℝ) ≤ ((gap b-center b mode+((k : ℝ)+1)/anchor)/suffixDegree mode)*L from ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) Lp.le)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (branch mode).2).mpr
    rw [mul_comm]
    exact i.trans (mul_le_mul_of_nonneg_right (add_le_add_right strip _) Lp.le)
  obtain ⟨ell4,ellA⟩ := log_lower_fits (l := l) A lc round room
  have v0 := PivotHarmonicMesh32.profile_nonneg (looseSlot b anchor mode k)
  have near := near_harmonic_at theta large v0 rowsSub geometry ell4 ellA
    (bins := 32) (lower := 17.248*log 2) (fun _ => T) geom
    (fun m hm c rest style rowGeom q hq => smooth m hm c rest style rowGeom q hq) (by
      intro U up ulog
      apply PivotHarmonicMesh32.harmonic_box up ulog
      intro p hp
      obtain ⟨pMem,odd⟩ := mem_filter.mp hp
      obtain ⟨prime,_,upper⟩ := prime_log_region pMem
      exact ⟨prime,odd,(log_le_iff_le_exp (Nat.cast_pos.mpr prime.pos)).mp upper |>.trans_eq (exp_log up)⟩)
  have loose0 : 0 < looseLower b anchor n mode k := by
    have δcap : delta/log 2 < 8 := (div_lt_iff₀ lp).mpr (by norm_num [delta]; linarith only [Real.log_two_gt_d9])
    have c : 0 < center b mode-((k : ℝ)+1)/anchor-delta/(anchor*log 2) := by
      rw [show delta/(anchor*log 2)=(delta/log 2)/anchor by field_simp]
      rw [sub_sub,←add_div]
      apply sub_pos.mpr
      exact (div_lt_iff₀ ap).2 (by linarith only [room,δcap])
    exact mul_pos c Lp
  have mono : looseLower b anchor n mode k ≤ logLowerAt b anchor n mode k l := by
    unfold looseLower logLowerAt
    exact mul_le_mul_of_nonneg_right (by linarith only [(width_bounds ap round k l).2]) Lp.le
  exact near.trans (mul_le_mul_of_nonneg_left
    (sharp_triangle_antitone_lower (branch mode).1.le loose0 mono ellA) v0)

#print axioms near_harmonic
#print axioms area_harmonic

end
end OppermannP2.JointPivotHarmonicRatio
