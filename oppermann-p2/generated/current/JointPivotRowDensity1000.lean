import JointPivotPrimeMass
import JointPivotPhysical1000
import SmoothPrimeTail

/-! Turn the coupled head/pivot estimate into an actual short-row
bound. The residual count stays attached to its own quotient box. -/

namespace OppermannP2.JointPivotRowDensity1000

open Finset Real
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open TentTailCount (reference logReference cutoff)
open ScoreSievePhysicalAxes (ordinarySet mem_ordinarySet)
open ScoreSievePhysicalPackets (rowWord)
open ShiftedTailTransport (headPrime pivotPrime tailRowsAt tailColsAt)
open HeadTailPhysicalCuts (suffixMode)
open HeadTailPairDensity (primeBand)
open PivotRectangleSupport (RetainsTests)
open PivotSmoothCount (count)
open SmoothReciprocalEnergy (Supported)
open JointPivotPhysical1077 (degree suffixDegree areaLoss roundingSlope chargeSlack quotientLog)
open JointPivotPhysical1000 JointPivotPrimeMass
open private short_read_at from ShiftedTailTransport
open scoped Classical

noncomputable section

def pairScope (v a ell : ℝ) : Finset (Σ _ : ℕ, ℕ) :=
  (primeBand ell a).sigma fun p => primeBand (log (p:ℝ)) (innerTop v a (log (p:ℝ)))

def chosenPair (m : ℕ) : Σ _ : ℕ, ℕ := ⟨pivotPrime m,headPrime m⟩
def factorProduct (z : Σ _ : ℕ, ℕ) : ℕ := z.1*z.2

def residualFamily (rows : Finset ℕ) (z : Σ _ : ℕ, ℕ) : Finset ℕ :=
  (rows.filter fun m => chosenPair m=z).image fun m => m/factorProduct z

theorem chosen_pair_support {n m c : ℕ} {h : ℝ} {x : Cell} {k l : ℕ} {rest : List ℕ}
    (geom : NearRow n m c h x k l rest) :
    let mode := suffixMode n c
    let a := center mode*logReference n
    let ell := (center mode-frozenWidth k l-EulerScoreLaw.delta/(1000*log 2))*logReference n
    chosenPair m ∈ pairScope (degree mode) a ell := by
  intro mode a ell
  have ord (q : ℕ) (hq : q∈ordinarySet (reference n)) : q.Prime := (mem_ordinarySet.mp hq).1
  have p := ord _ (geom.stopped.ordinary (pivotPrime m) (by simp))
  have q := ord _ (geom.stopped.ordinary (headPrime m) (by simp))
  have pw : List.Pairwise (fun x y : ℕ => y≤x) (rowWord m) :=
    m.primeFactors.pairwise_sort (· ≥ ·)
  rw [geom.stopped.word,List.pairwise_cons] at pw
  have headAbove : log (pivotPrime m:ℝ) ≤ log (headPrime m:ℝ) :=
    log_le_log (Nat.cast_pos.mpr p.pos) (Nat.cast_le.mpr (pw.1 _ (by simp)))
  have pLo : ell ≤ log (pivotPrime m:ℝ) := (geom.band _ (by simp)).1
  have pair := geom.primePair
  have v0 : 0 ≤ degree mode := by cases h : mode <;> norm_num [degree,h]
  have act : (degree mode+1)*a = gap*logReference n := by
    unfold a
    rw [←mul_assoc,←JointPivotUniformPhysical.center_mul]
  change log (headPrime m:ℝ)+degree mode*log (pivotPrime m:ℝ) ≤ _ at pair
  rw [←act] at pair
  have pHi : log (pivotPrime m:ℝ) ≤ a := by
    have h : (degree mode+1)*log (pivotPrime m:ℝ) ≤ (degree mode+1)*a := by
      linarith only [pair,headAbove]
    exact le_of_mul_le_mul_left h (by linarith only [v0])
  have qHi : log (headPrime m:ℝ) ≤ innerTop (degree mode) a (log (pivotPrime m:ℝ)) := by
    unfold innerTop
    linarith only [pair]
  exact mem_sigma.mpr ⟨mem_prime_log_region p pLo pHi,mem_prime_log_region q headAbove qHi⟩

private theorem product_positive {v a ell : ℝ} {z : Σ _ : ℕ, ℕ}
    (hz : z ∈ pairScope v a ell) : 0<factorProduct z := by
  obtain ⟨hp,hq⟩ := mem_sigma.mp hz
  exact Nat.mul_pos (prime_log_region hp).1.pos (prime_log_region hq).1.pos

theorem short_harmonic_le_card {rows : Finset ℕ} {N : ℝ}
    (np : 0 < N) (lower : ∀ m∈rows,N ≤ (m:ℝ)) :
    NarrowBandEnergy.harmonic rows ≤ (rows.card:ℝ)/N := by
  unfold NarrowBandEnergy.harmonic
  calc
    _ ≤ ∑ _ ∈ rows, 1/N :=
      sum_le_sum fun m hm => one_div_le_one_div_of_le np (lower m hm)
    _ = _ := by simp [div_eq_mul_inv]

/-- Price a masked row set by its coupled prime pairs. A missing pair has
an empty residual fiber and requires no smoothness hypothesis. -/
theorem card_le_coupled_mass {rows : Finset ℕ} {N v a ell C : ℝ}
    (np : 0 < N) (C0 : 0 ≤ C)
    (pairs : ∀ m∈rows,chosenPair m∈pairScope v a ell)
    (divides : ∀ m∈rows,factorProduct (chosenPair m)∣m)
    (pay : ∀ z∈pairScope v a ell,(residualFamily rows z).Nonempty →
      count (residualFamily rows z) (N/factorProduct z) ≤ C) :
    (rows.card:ℝ)/N ≤ C*JointPivotPrimeMass.mass v a ell := by
  have f (z : Σ _ : ℕ, ℕ) (hz : z∈pairScope v a ell) :
      ((rows.filter fun m => chosenPair m=z).card:ℝ) ≤ C*(N/factorProduct z) := by
    have product := product_positive hz
    have fib : (rows.filter fun m => chosenPair m=z).card = (residualFamily rows z).card := by
      apply (card_image_of_injOn ?_).symm
      intro m hm m' hm' eq
      obtain ⟨inm,zM⟩ := mem_filter.mp hm
      obtain ⟨inm',zM'⟩ := mem_filter.mp hm'
      have d := zM ▸ divides m inm
      have d' := zM' ▸ divides m' inm'
      exact (Nat.div_mul_cancel d).symm.trans ((congrArg (fun j => j*factorProduct z) eq).trans
        (Nat.div_mul_cancel d'))
    rw [fib]
    by_cases active : (residualFamily rows z).Nonempty
    · exact (div_le_iff₀ (div_pos np (Nat.cast_pos.mpr product))).mp (pay z hz active)
    · simp only [Finset.not_nonempty_iff_eq_empty.mp active,card_empty,Nat.cast_zero]
      positivity
  have grouped : (rows.card:ℝ) = ∑ z∈pairScope v a ell,((rows.filter fun m => chosenPair m=z).card:ℝ) := by
    exact_mod_cast (card_eq_sum_card_fiberwise pairs)
  rw [grouped,div_le_iff₀ np,show C*JointPivotPrimeMass.mass v a ell*N =
    (C*N)*JointPivotPrimeMass.mass v a ell by ring]
  unfold JointPivotPrimeMass.mass pairScope at *
  rw [mul_sum]
  refine (sum_le_sum f).trans_eq ?_
  rw [sum_sigma]
  apply sum_congr rfl
  intro p hp
  rw [NarrowBandEnergy.harmonic,mul_sum,mul_sum]
  apply sum_congr rfl
  intro q hq
  have pp : (p:ℝ)≠0 := Nat.cast_ne_zero.mpr (prime_log_region hp).1.ne_zero
  have qp : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr (prime_log_region hq).1.ne_zero
  unfold factorProduct
  push_cast
  field_simp [pp,qp]

private theorem prime_mem_of_dvd_prod {q : ℕ} (prime : q.Prime) (rest : List ℕ)
    (primes : ∀ p ∈ rest,p.Prime) (dvd : q ∣ rest.prod) : q∈rest := by
  induction rest with
  | nil => exact (prime.not_dvd_one dvd).elim
  | cons p rest ih =>
    rcases (prime.dvd_mul.mp dvd) with h|h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq prime (primes p (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun p hp => primes p (by simp [hp])) h))

theorem residual_support {n : ℕ} {rows : Finset ℕ} {x : Cell}
    {terminal : ℕ → ℤ} {h : ℝ} {k l : ℕ} {mode : Bool} {T : ℝ}
    (large : 3 ≤ cutoff n) (rowsSub : rows ⊆ tailRowsAt n boundary terminal x)
    (geometry : ∀ m∈rows,∃ c rest, suffixMode n c=mode ∧ NearRow n m c h x k l rest)
    {z : Σ _ : ℕ, ℕ}
    (smooth : ∀ m∈rows,∀ c rest,suffixMode n c=mode → NearRow n m c h x k l rest →
      chosenPair m=z → ∀ q∈rest,log (q:ℝ) ≤ log T) :
    Supported ((primeBand 0 (log T)).filter Odd) (residualFamily rows z) ((2:ℝ)^x.2/factorProduct z) := by
  intro d hd
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hd
  obtain ⟨hm,eq⟩ := mem_filter.mp hm
  obtain ⟨c,rest,style,geom⟩ := geometry m hm
  obtain ⟨valid,box,odd,_⟩ := short_read_at large (rowsSub hm)
  have ord : ∀ q∈rest,q.Prime := fun q hq =>
    (mem_ordinarySet.mp (geom.stopped.ordinary q (by simp [hq]))).1
  have pp : 0 < pivotPrime m :=
    (mem_ordinarySet.mp (geom.stopped.ordinary _ (by simp))).1.pos
  have qp : 0 < headPrime m :=
    (mem_ordinarySet.mp (geom.stopped.ordinary _ (by simp))).1.pos
  have dp : 0 < factorProduct z := by rw [←eq]; exact Nat.mul_pos pp qp
  have factor : rest.prod*factorProduct z=m := by
    rw [←eq]
    unfold factorProduct chosenPair
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using geom.stopped.factor
  have rd : m/factorProduct z=rest.prod := by rw [←factor,Nat.mul_div_left _ dp]
  have prodDvd : rest.prod ∣ m := ⟨factorProduct z,factor.symm⟩
  have oddProd : Odd rest.prod := by
    have oddMul : Odd (rest.prod*factorProduct z) := by rwa [factor]
    exact (Nat.odd_mul.mp oddMul).1
  have rp : (0:ℝ)<factorProduct z := Nat.cast_pos.mpr dp
  have rFactor : (rest.prod:ℝ)*(factorProduct z:ℝ)=m := by exact_mod_cast factor
  have low : (2:ℝ)^x.2 ≤ (m:ℝ) := by exact_mod_cast (mem_Ico.mp box).1
  have high : (m:ℝ) < 2*(2:ℝ)^x.2 := by exact_mod_cast (mem_Ico.mp box).2
  rw [rd]
  refine ⟨(div_le_iff₀ rp).mpr (by rwa [rFactor]),?_,
    oddProd,valid.2.1.squarefree_of_dvd prodDvd,?_⟩
  · rw [←mul_div_assoc]
    exact (lt_div_iff₀ rp).mpr (by rwa [rFactor])
  · intro q hq
    have ⟨pq,dvd,_⟩ := Nat.mem_primeFactors.mp hq
    refine mem_filter.mpr ⟨mem_prime_log_region pq (log_nonneg (by exact_mod_cast pq.one_le))
      (smooth m hm c rest style geom eq q (prime_mem_of_dvd_prod pq rest ord dvd)),?_⟩
    obtain ⟨i,hi⟩ := dvd
    rw [hi] at oddProd
    exact (Nat.odd_mul.mp oddProd).1

def logLower (n : ℕ) (mode : Bool) (k l : ℕ) : ℝ :=
  (center mode-frozenWidth k l-EulerScoreLaw.delta/(1000*log 2))*logReference n

def rowScope (n : ℕ) (mode : Bool) (k l : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  pairScope (degree mode) (center mode*logReference n) (logLower n mode k l)

/-- A smooth count on each actual quotient box pays the full harmonic
mass of a row mask. For a given mode, all its rows share the same prime
triangle even when their passing columns differ. -/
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
      (j:ℝ)/bins * log (T z) ≤ log ((2:ℝ)^x.2/factorProduct z))
    (smooth : ∀ m∈rows,∀ c rest,suffixMode n c=mode → NearRow n m c h x k l rest →
      ∀ q∈rest, log (q:ℝ) ≤ log (T (chosenPair m)))
    (profile : ∀ {U : ℝ}, 0 < U → lower ≤ log U →
      PivotSmoothCount.BoxCount ((primeBand 0 (log U)).filter Odd) U bins j C) :
    NarrowBandEnergy.harmonic rows ≤ C*sharpTriangle
      (degree mode) (center mode*logReference n) (logLower n mode k l) := by
  let N := (2:ℝ)^x.2
  have np : 0 < N := by unfold N; positivity
  have support (m : ℕ) (hm : m∈rows) : chosenPair m∈rowScope n mode k l := by
    obtain ⟨c,rest,style,rowGeom⟩ := geometry m hm
    simpa only [rowScope,logLower,style] using chosen_pair_support rowGeom
  have divides (m : ℕ) (hm : m∈rows) : factorProduct (chosenPair m)∣m := by
    obtain ⟨_,_,_,rowGeom⟩ := geometry m hm
    exact ⟨_,by simpa only [factorProduct,chosenPair,Nat.mul_comm] using rowGeom.stopped.factor.symm⟩
  have point (z : Σ _ : ℕ, ℕ) (hz : z∈rowScope n mode k l)
      (active : (residualFamily rows z).Nonempty) :
      count (residualFamily rows z) (N/factorProduct z) ≤ C := by
    obtain ⟨tp,tmin,lb⟩ := scale z hz active
    have zp := product_positive hz
    apply profile tp tmin (div_pos np (Nat.cast_pos.mpr zp)) lb
    apply residual_support large rowsSub geometry
    intro m hm c rest s rowGeom mz q hq
    simpa only [mz] using smooth m hm c rest s rowGeom q hq
  have bounds : ∀ m∈rows,N ≤ (m:ℝ) := by
    intro m hm
    have box := (short_read_at large (rowsSub hm)).2.1
    unfold N
    exact_mod_cast (mem_Ico.mp box).1
  have v0 : 0 ≤ degree mode := by cases mode <;> norm_num [degree]
  exact (short_harmonic_le_card np bounds).trans
    ((card_le_coupled_mass np C0 support divides point).trans
      (mul_le_mul_of_nonneg_left (mass_le_sharp_triangle theta v0 small lo) C0))

#print axioms chosen_pair_support
#print axioms card_le_coupled_mass
#print axioms residual_support
#print axioms near_harmonic_of_profile

end
end OppermannP2.JointPivotRowDensity1000
