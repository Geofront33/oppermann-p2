import NearLeadingPrimeBand1000

/-! The two marked-energy prices apply to the same column set. An area
certificate can use their minimum before summing energies and applying
the original complete-kernel Cauchy inequality. -/

namespace OppermannP2.NearMarkedBandEnergy1000

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSievePhysicalPackets (mark)
open ShiftedTailTransport (witnessedTailColsAt)
open ActualMarkedIdentityBox (guardedEnergy)
open TailHeight (height2 height2_log)
open OccupiedSmoothEnergy (ordinaryPool)
open NearActualPeelMass1000
open NearReciprocalPeel1000 (harmonic44 harmonic_at44)
open SmoothProfileRecurrence (profile profile_nonneg)
open private long_read_at from ShiftedTailTransport
open private quotient_squarefree mark_dvd from OccupiedNarrowBandEnergy
open scoped Classical

noncomputable section

theorem marked_smooth_mass_of_bound {n : ℕ} {b T α β B : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    {A : Finset ℕ} (height : 1 ≤ logReference n) (bhi : b ≤ 0.467)
    (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (sub : A ⊆ witnessedTailColsAt n b terminal k false)
    (smooth : ∀ m ∈ A, ∀ q ∈ (m/mark n m).primeFactors, (q : ℝ) ≤ T)
    (span : ∀ m ∈ A, α ≤ log ((m/mark n m : ℕ) : ℝ) ∧
      log ((m/mark n m : ℕ) : ℝ) ≤ β)
    (bound : ∀ (P : Finset ℕ), (∀ q∈P,q.Prime ∧ Odd q ∧ (q:ℝ) ≤ T) →
      SmoothHarmonicProfile.Supported P (quotientSet n A) (exp α) (exp β) →
      (∑ u∈quotientSet n A,1/(u:ℝ)) ≤ B) :
    (∑ u ∈ quotientSet n A, 1/(u : ℝ)) ≤ B := by
  let Q := ordinaryPool n A
  have primes (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ Odd q ∧ (q : ℝ) ≤ T := by
    obtain ⟨m,hm,factor⟩ := mem_biUnion.mp hq
    obtain ⟨prime,odd,_⟩ := OccupiedSmoothSupport.witnessed_factor height bhi large choices (sub hm) factor
    exact ⟨prime,odd,smooth _ hm _ factor⟩
  have supported : SmoothHarmonicProfile.Supported Q (quotientSet n A) (exp α) (exp β) := by
    intro u hu
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hu
    have data := long_read_at large (mem_inter.mp (sub hm)).1
    have square := quotient_squarefree n m data.1.2
    have pos : 0 < ((m/mark n m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero square.ne_zero)
    have odd := data.2.2.2.1
    rw [← Nat.mul_div_cancel' (mark_dvd n m data.1.2)] at odd
    obtain ⟨left,right⟩ := span m hm
    exact ⟨(le_log_iff_exp_le pos).mp left,(log_le_iff_le_exp pos).mp right,
      (Nat.odd_mul.mp odd).2,square,fun q hq => mem_biUnion.mpr ⟨m,hm,hq⟩⟩
  exact bound Q primes supported

theorem marked_smooth_mass {n : ℕ} {b T α β : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    {A : Finset ℕ} {j : ℕ} (height : 1 ≤ logReference n) (bhi : b ≤ 0.467)
    (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (sub : A ⊆ witnessedTailColsAt n b terminal k false) (ht : (2 : ℝ)^44 ≤ T)
    (smooth : ∀ m ∈ A, ∀ q ∈ (m/mark n m).primeFactors, (q : ℝ) ≤ T)
    (span : ∀ m ∈ A, α ≤ log ((m/mark n m : ℕ) : ℝ) ∧
      log ((m/mark n m : ℕ) : ℝ) ≤ β)
    (order : α ≤ β) (mesh : (j : ℝ)/32*log T ≤ α) :
    (∑ u ∈ quotientSet n A, 1/(u : ℝ)) ≤ profile harmonic44 j*(1+(β-α)/2) := by
  refine marked_smooth_mass_of_bound height bhi large choices sub smooth span ?_
  intro Q primes supported
  have result := harmonic_at44 ht Q primes j (exp_pos α) (exp_le_exp.mpr order)
    (by simpa only [log_exp, Nat.cast_ofNat] using mesh) supported
  have width0 : 0 < SmoothHarmonicProfile.normalizedWidth (exp α) (exp β) := by
    unfold SmoothHarmonicProfile.normalizedWidth
    rw [log_exp,log_exp]
    linarith only [order]
  unfold SmoothHarmonicProfile.mass at result
  have result := (div_le_iff₀ width0).mp result
  simpa only [SmoothHarmonicProfile.normalizedWidth,log_exp] using result

theorem marked_peeled_band {n : ℕ} {b T α β low high c : ℝ}
    {terminal : ℕ → ℤ} {k : Cell} {A : Finset ℕ} {j : ℕ}
    (height : 1000 ≤ height2 n) (bhi : b ≤ 0.467) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (sub : A ⊆ witnessedTailColsAt n b terminal k false)
    (tagged : ∀ m ∈ A, mark n m ≠ 1) (ht : (2 : ℝ)^44 ≤ T)
    (cut : 77 ≤ c*logReference n) (tagLow : ∀ m ∈ A, c*logReference n ≤ log (mark n m : ℝ))
    (low43 : 0.043 ≤ low) (bandOrder : low ≤ high)
    (band : ∀ m ∈ A, low*logReference n ≤ log (leading (m/mark n m) : ℝ) ∧
      log (leading (m/mark n m) : ℝ) ≤ high*logReference n)
    (span : ∀ m ∈ A, α ≤ log ((m/mark n m : ℕ) : ℝ) ∧
      log ((m/mark n m : ℕ) : ℝ) ≤ β)
    (cap : min (high*logReference n) (((0.55-c-2*low)/3)*logReference n) ≤ log T)
    (mesh : (j : ℝ)/32*log T ≤ max 0 (α-high*logReference n)) (order : α ≤ β) :
    let L := logReference n
    let x := (high-low)/low
    let t₀ := low*(1000*0.6931471803)
    let m := x-x^2/2+x^3/3 + 151.3/(4*t₀^4)+181.56/t₀^5+1/(2 : ℝ)^43
    4*((2^k.1 : ℕ) : ℝ)*guardedEnergy n b A ≤
      (2.004*(1-(263/125 : ℝ)*c)^2/(c*L))*
        (m*(profile harmonic44 j*(1+(β-α)/2))) := by
  intro L x t₀ m
  have Llo := NearActualEnergy1000.height_floor height
  have L1 : 1 ≤ L := by change 1 ≤ logReference n; linarith only [Llo]
  have lp : 0 < L := zero_lt_one.trans_le L1
  have qmass := peeled_mass L1 bhi large choices sub tagged ht tagLow
    (le_refl (low*L)) band span cap mesh
  have pband := leading_prime_band large sub band
  have pquote := NearLeadingPrimeBand1000.reciprocal_band (leadingSet n A) height low43 bandOrder
    (by simpa only [height2_log] using pband)
  have width0 : 0 ≤ 1+(β-α)/2 := by linarith only [order]
  have factor0 : 0 ≤ profile harmonic44 j*(1+(β-α)/2) :=
    mul_nonneg (profile_nonneg _ _) width0
  have bound := qmass.trans (mul_le_mul_of_nonneg_right pquote factor0)
  have energy := NearActualEnergy1000.marked_energy lp large cut sub tagged tagLow bound
  have cancel : (263/125 : ℝ)*(c*logReference n)/logReference n = (263/125 : ℝ)*c := by
    have lp' : 0 < logReference n := lp
    field_simp [lp'.ne']
  simpa only [cancel, L, m, x, t₀] using energy

/-- A fixed list of real cut points can price the energy with any
overlap convention at endpoints. The physical columns remain a single
set for the subsequent complete-kernel bound. -/
theorem energy_le_intervals {n bins : ℕ} {b M : ℝ} {A : Finset ℕ}
    (M0 : 0 ≤ M) (pos : 0 < bins) (position : ℕ → ℝ) (edge : ℕ → ℝ)
    (span : ∀ m ∈ A, edge 0 ≤ position m ∧ position m ≤ edge bins)
    (price : ℕ → ℝ) (pay : ∀ j ∈ range bins,
      4*M*guardedEnergy n b (A.filter (fun m => edge j ≤ position m ∧ position m ≤ edge (j+1))) ≤ price j) :
    4*M*guardedEnergy n b A ≤ ∑ j ∈ range bins, price j := by
  have find (x : ℝ) (lo : edge 0 ≤ x) :
      ∀ k : ℕ, 0 < k → x ≤ edge k → ∃ j < k, edge j ≤ x ∧ x ≤ edge (j+1) := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro _ upper
      by_cases empty : k = 0
      · subst k
        exact ⟨0,Nat.zero_lt_one,lo,upper⟩
      · rcases le_total x (edge k) with hk | hk
        · obtain ⟨j,hj,hleft,hright⟩ := ih (Nat.pos_of_ne_zero empty) hk
          exact ⟨j,by omega,hleft,hright⟩
        · exact ⟨k,Nat.lt_succ_self _,hk,upper⟩
  classical
  have exists_bin (m : ℕ) (hm : m ∈ A) :
      ∃ j < bins, edge j ≤ position m ∧ position m ≤ edge (j+1) :=
    find (position m) (span m hm).1 bins pos (span m hm).2
  let index (m : ℕ) : ℕ := if h : m ∈ A then Classical.choose (exists_bin m h) else 0
  have spec (m : ℕ) (hm : m ∈ A) :
      index m < bins ∧ edge (index m) ≤ position m ∧ position m ≤ edge (index m+1) := by
    simpa only [index,dite_eq_left hm] using Classical.choose_spec (exists_bin m hm)
  have inside (m : ℕ) (hm : m ∈ A) : index m ∈ range bins := mem_range.mpr (spec m hm).1
  have cap (j : ℕ) (hj : j ∈ range bins) :
      4*M*guardedEnergy n b (A.filter (fun m => index m = j)) ≤ price j := by
    have sub : A.filter (fun m => index m = j) ⊆
        A.filter (fun m => edge j ≤ position m ∧ position m ≤ edge (j+1)) := by
      intro m hm
      obtain ⟨hm,eq⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨hm,eq ▸ (spec m hm).2⟩
    have h := sum_le_sum_of_subset_of_nonneg sub
      (f := fun m => ‖ShiftedTailTransport.guardedColumnAt n b m/(m : ℂ)‖^2)
      (fun _ _ _ => sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (pay j hj)
  have eq : guardedEnergy n b A =
      ∑ j ∈ range bins, guardedEnergy n b (A.filter (fun m => index m = j)) :=
    (sum_fiberwise_of_maps_to inside
      (fun m => ‖ShiftedTailTransport.guardedColumnAt n b m/(m : ℂ)‖^2)).symm
  rw [eq,mul_sum]
  exact sum_le_sum cap

#print axioms marked_smooth_mass
#print axioms marked_smooth_mass_of_bound
#print axioms marked_peeled_band
#print axioms energy_le_intervals

end
end OppermannP2.NearMarkedBandEnergy1000
