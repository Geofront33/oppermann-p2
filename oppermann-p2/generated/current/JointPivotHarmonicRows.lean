import JointPivotRowDensity1000
import PivotSmoothHarmonic

/-! Price actual short rows by the exact reciprocal weights of their
two leading primes and their residual squarefree word. -/

namespace OppermannP2.JointPivotHarmonicRows

open Finset Real
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open TentTailCount (logReference cutoff reference)
open ShiftedTailTransport (tailRowsAt headPrime pivotPrime)
open HeadTailPhysicalCuts (suffixMode)
open EulerScoreLaw (delta)
open ScoreSievePhysicalAxes (ordinarySet mem_ordinarySet)
open ScoreSievePhysicalPackets (rowWord)
open SmoothReciprocalEnergy (Supported)
open JointPivotPhysical1077 (degree)
open JointPivotPhysical1000 JointPivotPrimeMass JointPivotRowDensity1000
open HeadTailPairDensity (primeBand)
open private product_positive prime_mem_of_dvd_prod from JointPivotRowDensity1000
open private short_read_at from ShiftedTailTransport
open scoped Classical

noncomputable section

theorem harmonic_le_coupled_mass {rows : Finset ℕ} {v a ell C : ℝ}
    (C0 : 0 ≤ C) (pairs : ∀ m∈rows, chosenPair m ∈ pairScope v a ell)
    (divides : ∀ m∈rows, factorProduct (chosenPair m) ∣ m)
    (pay : ∀ z∈pairScope v a ell, (residualFamily rows z).Nonempty →
      PivotSmoothHarmonic.harmonic (residualFamily rows z) ≤ C) :
    NarrowBandEnergy.harmonic rows ≤ C*JointPivotPrimeMass.mass v a ell := by
  let F (z : Σ _ : ℕ, ℕ) := rows.filter fun m => chosenPair m=z
  have exactMass (z : Σ _ : ℕ, ℕ) (hz : z∈pairScope v a ell) :
      (∑ m ∈ F z,1/(m : ℝ)) =
        (1/(factorProduct z : ℝ))*PivotSmoothHarmonic.harmonic (residualFamily rows z) := by
    have fp := product_positive hz
    have dvd (m : ℕ) (hm : m ∈ F z) : factorProduct z ∣ m := by
      obtain ⟨inm,zM⟩ := mem_filter.mp hm
      exact zM ▸ divides m inm
    have inj : Set.InjOn (fun m : ℕ => m/factorProduct z) (F z) := by
      intro m hm m' hm' eq
      exact (Nat.div_mul_cancel (dvd m hm)).symm.trans
        ((congrArg (fun j => j*factorProduct z) eq).trans (Nat.div_mul_cancel (dvd m' hm')))
    unfold PivotSmoothHarmonic.harmonic residualFamily
    change (∑ m ∈ F z,1/(m : ℝ)) =
      (1/(factorProduct z : ℝ))*∑ u ∈ (F z).image (fun m => m/factorProduct z),1/(u : ℝ)
    rw [sum_image inj,mul_sum]
    apply sum_congr rfl
    intro m hm
    have prod : ((m/factorProduct z : ℕ) : ℝ)*(factorProduct z : ℝ) = m := by
      exact_mod_cast Nat.div_mul_cancel (dvd m hm)
    rw [one_div,one_div,one_div,← mul_inv, mul_comm,prod]
  have bound (z : Σ _ : ℕ, ℕ) (hz : z∈pairScope v a ell) :
      (∑ m ∈ F z,1/(m : ℝ)) ≤ C*(1/(factorProduct z : ℝ)) := by
    have cap : PivotSmoothHarmonic.harmonic (residualFamily rows z) ≤ C := by
      by_cases active : (residualFamily rows z).Nonempty
      · exact pay z hz active
      · simpa [Finset.not_nonempty_iff_eq_empty.mp active, PivotSmoothHarmonic.harmonic] using C0
    rw [exactMass z hz,mul_comm C]
    exact mul_le_mul_of_nonneg_left cap (by positivity)
  unfold NarrowBandEnergy.harmonic
  rw [←sum_fiberwise_of_maps_to pairs]
  refine (sum_le_sum bound).trans_eq ?_
  unfold JointPivotPrimeMass.mass pairScope
  rw [←mul_sum,sum_sigma]
  congr 1
  apply sum_congr rfl
  intro p hp
  rw [NarrowBandEnergy.harmonic,mul_sum]
  apply sum_congr rfl
  intro q hq
  unfold factorProduct
  push_cast
  rw [one_div,mul_inv]
  simp only [one_div]

def logLowerAt (b anchor : ℝ) (n : ℕ) (mode : Bool) (k l : ℕ) : ℝ :=
  (JointPivotUniformPhysical.center b mode-JointPivotUniformPhysical.frozenWidth anchor k l-
    delta/(anchor*log 2))*logReference n

def rowScopeAt (b anchor : ℝ) (n : ℕ) (mode : Bool) (k l : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  pairScope (degree mode) (JointPivotUniformPhysical.center b mode*logReference n)
    (logLowerAt b anchor n mode k l)

private theorem chosen_pair_at {n m c : ℕ} {b anchor h : ℝ} {x : Cell} {k l : ℕ} {rest : List ℕ}
    (geom : JointPivotUniformPhysical.NearRow n m c b anchor h x k l rest) :
    chosenPair m ∈ rowScopeAt b anchor n (suffixMode n c) k l := by
  let mode := suffixMode n c
  let a := JointPivotUniformPhysical.center b mode*logReference n
  let ell := logLowerAt b anchor n mode k l
  change chosenPair m ∈ pairScope (degree mode) a ell
  have prime (q : ℕ) (hq : q ∈ ordinarySet (reference n)) : q.Prime := (mem_ordinarySet.mp hq).1
  have pp := prime _ (geom.stopped.ordinary (pivotPrime m) (by simp))
  have qp := prime _ (geom.stopped.ordinary (headPrime m) (by simp))
  have sorted : List.Pairwise (fun x y : ℕ => y ≤ x) (rowWord m) :=
    m.primeFactors.pairwise_sort (· ≥ ·)
  rw [geom.stopped.word,List.pairwise_cons] at sorted
  have bot : log (pivotPrime m : ℝ) ≤ log (headPrime m : ℝ) :=
    log_le_log (Nat.cast_pos.mpr pp.pos) (Nat.cast_le.mpr (sorted.1 _ (by simp)))
  have pair := geom.primePair
  have nonneg : 0 ≤ degree mode := by cases mode <;> norm_num [degree]
  have act : (degree mode+1)*a = JointPivotUniformPhysical.gap b*logReference n := by
    unfold a
    rw [←mul_assoc,←JointPivotUniformPhysical.center_mul]
  change log (headPrime m : ℝ)+degree mode*log (pivotPrime m : ℝ) ≤ _ at pair
  rw [←act] at pair
  have t : (degree mode+1)*log (pivotPrime m : ℝ) ≤ (degree mode+1)*a := by
    linarith only [bot,pair]
  have hi : log (pivotPrime m : ℝ) ≤ a :=
    le_of_mul_le_mul_left t (by linarith only [nonneg])
  have qHi : log (headPrime m : ℝ) ≤ innerTop (degree mode) a (log (pivotPrime m : ℝ)) := by
    unfold innerTop
    linarith only [pair]
  exact mem_sigma.mpr ⟨mem_prime_log_region pp (geom.band (pivotPrime m) (by simp)).1 hi,
    mem_prime_log_region qp bot qHi⟩

private theorem residual_at {n : ℕ} {rows : Finset ℕ} {x : Cell}
    {terminal : ℕ → ℤ} {b anchor h : ℝ} {k l : ℕ} {mode : Bool} {T : ℝ}
    (large : 3 ≤ cutoff n) (sub : rows ⊆ tailRowsAt n b terminal x)
    (geom : ∀ m∈rows,∃ c rest,suffixMode n c=mode ∧ JointPivotUniformPhysical.NearRow n m c b anchor h x k l rest)
    {z : Σ _ : ℕ, ℕ}
    (smooth : ∀ m∈rows,∀ c rest,suffixMode n c=mode →
      JointPivotUniformPhysical.NearRow n m c b anchor h x k l rest →
      chosenPair m=z → ∀ p∈rest,log (p : ℝ) ≤ log T) :
    Supported ((primeBand 0 (log T)).filter Odd) (residualFamily rows z) ((2 : ℝ)^x.2/factorProduct z) := by
  intro d hd
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hd
  obtain ⟨hm,eq⟩ := mem_filter.mp hm
  obtain ⟨c,rest,style,rowGeom⟩ := geom m hm
  obtain ⟨valid,box,odd,_⟩ := short_read_at large (sub hm)
  have ord (p : ℕ) (hp : p ∈ rest) : p.Prime :=
    (mem_ordinarySet.mp (rowGeom.stopped.ordinary p (by simp [hp]))).1
  have pp : 0 < pivotPrime m := (mem_ordinarySet.mp (rowGeom.stopped.ordinary _ (by simp))).1.pos
  have qp : 0 < headPrime m := (mem_ordinarySet.mp (rowGeom.stopped.ordinary _ (by simp))).1.pos
  have dp : 0 < factorProduct z := by
    rw [←eq]
    exact Nat.mul_pos pp qp
  have factor : rest.prod*factorProduct z=m := by
    rw [←eq]
    unfold factorProduct chosenPair
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using rowGeom.stopped.factor
  have rd : m/factorProduct z=rest.prod := by rw [←factor,Nat.mul_div_left _ dp]
  have oddProd : Odd rest.prod := (Nat.odd_mul.mp (factor ▸ odd : Odd (rest.prod*factorProduct z))).1
  have rp : (0 : ℝ) < factorProduct z := Nat.cast_pos.mpr dp
  have rFactor : (rest.prod : ℝ)*(factorProduct z : ℝ)=m := by exact_mod_cast factor
  have low : (2 : ℝ)^x.2 ≤ m := by exact_mod_cast (mem_Ico.mp box).1
  have high : (m : ℝ) < 2*(2 : ℝ)^x.2 := by exact_mod_cast (mem_Ico.mp box).2
  rw [rd]
  refine ⟨(div_le_iff₀ rp).mpr (by rwa [rFactor]),?_,oddProd,
    valid.2.1.squarefree_of_dvd ⟨factorProduct z,factor.symm⟩,?_⟩
  · rw [←mul_div_assoc]
    exact (lt_div_iff₀ rp).mpr (by rwa [rFactor])
  · intro q hq
    have ⟨pq,dvd,_⟩ := Nat.mem_primeFactors.mp hq
    refine mem_filter.mpr ⟨mem_prime_log_region pq (log_nonneg (by exact_mod_cast pq.one_le))
      (smooth m hm c rest style rowGeom eq q (prime_mem_of_dvd_prod pq rest ord dvd)),?_⟩
    obtain ⟨i,hi⟩ := dvd
    rw [hi] at oddProd
    exact (Nat.odd_mul.mp oddProd).1

/-- The same actual short-row estimate at any common split and any
height anchor. Only the admissible quotient radius and smoothness
conditions need to be supplied by the selected geometry. -/
theorem near_harmonic_at {n : ℕ} {rows : Finset ℕ} {x : Cell}
    {terminal : ℕ → ℤ} {b anchor h : ℝ} {k l j bins : ℕ} {mode : Bool} {C lower : ℝ}
    (theta : Theta4) (large : 3 ≤ cutoff n) (C0 : 0 ≤ C)
    (sub : rows ⊆ tailRowsAt n b terminal x)
    (geom : ∀ m∈rows,∃ c rest,suffixMode n c=mode ∧ JointPivotUniformPhysical.NearRow n m c b anchor h x k l rest)
    (small : 4 ≤ logLowerAt b anchor n mode k l)
    (lo : logLowerAt b anchor n mode k l ≤ JointPivotUniformPhysical.center b mode*logReference n)
    (T : (Σ _ : ℕ, ℕ) → ℝ)
    (scale : ∀ z∈rowScopeAt b anchor n mode k l, (residualFamily rows z).Nonempty →
      0 < T z ∧ lower ≤ log (T z) ∧
        (j : ℝ)/bins*log (T z) ≤ log ((2 : ℝ)^x.2/factorProduct z))
    (smooth : ∀ m∈rows,∀ c rest,suffixMode n c=mode →
      JointPivotUniformPhysical.NearRow n m c b anchor h x k l rest →
      ∀ p∈rest, log (p : ℝ) ≤ log (T (chosenPair m)))
    (profile : ∀ {U : ℝ}, 0 < U → lower ≤ log U →
      PivotSmoothHarmonic.Box ((primeBand 0 (log U)).filter Odd) U bins j C) :
    NarrowBandEnergy.harmonic rows ≤ C*sharpTriangle
      (degree mode) (JointPivotUniformPhysical.center b mode*logReference n)
      (logLowerAt b anchor n mode k l) := by
  have pivot (m : ℕ) (hm : m∈rows) : chosenPair m∈rowScopeAt b anchor n mode k l := by
    obtain ⟨c,rest,style,geo⟩ := geom m hm
    simpa only [style] using chosen_pair_at geo
  have divides (m : ℕ) (hm : m∈rows) : factorProduct (chosenPair m) ∣ m := by
    obtain ⟨_,_,_,geo⟩ := geom m hm
    exact ⟨_,by simpa only [factorProduct,chosenPair,Nat.mul_comm] using geo.stopped.factor.symm⟩
  have point (z : Σ _ : ℕ, ℕ) (hz : z∈rowScopeAt b anchor n mode k l)
      (nonempty : (residualFamily rows z).Nonempty) :
      PivotSmoothHarmonic.harmonic (residualFamily rows z) ≤ C := by
    obtain ⟨tp,tmin,lb⟩ := scale z hz nonempty
    have zp : (0 : ℝ) < factorProduct z := Nat.cast_pos.mpr (product_positive hz)
    apply profile tp tmin (div_pos (by positivity) zp) lb
    apply residual_at large sub geom
    intro m hm c rest style geo mz q hq
    simpa only [mz] using smooth m hm c rest style geo q hq
  have v0 : 0 ≤ degree mode := by cases mode <;> norm_num [degree]
  exact (harmonic_le_coupled_mass C0 pivot divides point).trans
    (mul_le_mul_of_nonneg_left (mass_le_sharp_triangle theta v0 small lo) C0)

/-- The existing physical short-row geometry works with a true reciprocal
profile on each quotient box. The count-based entry point is preserved. -/
theorem near_harmonic_of_profile {n : ℕ} {rows : Finset ℕ} {x : Cell}
    {terminal : ℕ → ℤ} {h : ℝ} {k l j bins : ℕ} {mode : Bool} {C lower : ℝ}
    (theta : Theta4) (large : 3 ≤ cutoff n) (C0 : 0 ≤ C)
    (rowsSub : rows ⊆ tailRowsAt n boundary terminal x)
    (geometry : ∀ m∈rows,∃ c rest,suffixMode n c=mode ∧ NearRow n m c h x k l rest)
    (small : 4 ≤ logLower n mode k l)
    (lo : logLower n mode k l ≤ center mode*logReference n)
    (T : (Σ _ : ℕ, ℕ) → ℝ)
    (scale : ∀ z∈rowScope n mode k l, (residualFamily rows z).Nonempty →
      0 < T z ∧ lower ≤ log (T z) ∧
        (j : ℝ)/bins*log (T z) ≤ log ((2 : ℝ)^x.2/factorProduct z))
    (smooth : ∀ m∈rows,∀ c rest,suffixMode n c=mode → NearRow n m c h x k l rest →
      ∀ q∈rest, log (q : ℝ) ≤ log (T (chosenPair m)))
    (profile : ∀ {U : ℝ}, 0 < U → lower ≤ log U →
      PivotSmoothHarmonic.Box ((primeBand 0 (log U)).filter Odd) U bins j C) :
    NarrowBandEnergy.harmonic rows ≤ C*sharpTriangle
      (degree mode) (center mode*logReference n) (logLower n mode k l) :=
  near_harmonic_at theta large C0 rowsSub geometry small lo T scale smooth profile

#print axioms harmonic_le_coupled_mass
#print axioms near_harmonic_of_profile
#print axioms near_harmonic_at

end
end OppermannP2.JointPivotHarmonicRows
