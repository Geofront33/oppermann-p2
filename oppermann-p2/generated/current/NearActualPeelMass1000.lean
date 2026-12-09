import NearActualEnergy1000

namespace OppermannP2.NearActualPeelMass1000

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes (ordinarySet primeWord)
open ScoreSievePhysicalPackets (mark columnWord)
open ShiftedTailTransport (witnessedTailColsAt)
open NearMarkedPeel1000
open NearReciprocalPeel1000
open SmoothProfileRecurrence (profile profile_nonneg)
open private long_read_at from ShiftedTailTransport
open private quotient_factors from OccupiedNarrowBandEnergy
open scoped Classical

noncomputable section

def leading (u : ℕ) : ℕ := (primeWord u.primeFactors).headD 0

abbrev quotientSet (n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  MarkedReciprocalEnergy.quotients A (mark n)

def leadingSet (n : ℕ) (A : Finset ℕ) : Finset ℕ := (quotientSet n A).image leading

theorem column_shape {n c : ℕ} {b : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (column : c ∈ witnessedTailColsAt n b terminal k false) :
    ∃ tail, columnWord n c = leading (c/mark n c)::tail := by
  have data := long_read_at large (mem_inter.mp column).1
  have nonempty : columnWord n c ≠ [] := data.2.2.2.2.resolve_left (by decide)
  obtain ⟨q,tail,shape⟩ := List.exists_cons_of_ne_nil nonempty
  have lead : leading (c/mark n c) = q := by
    unfold leading
    rw [quotient_factors n c data.1.2]
    change (columnWord n c).headD 0 = q
    rw [shape]
    rfl
  exact ⟨tail,by rw [lead,shape]⟩

theorem factor_le_leading {n c q : ℕ} {b : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (column : c ∈ witnessedTailColsAt n b terminal k false)
    (factor : q ∈ (c/mark n c).primeFactors) : q ≤ leading (c/mark n c) := by
  have data := long_read_at large (mem_inter.mp column).1
  rw [quotient_factors n c data.1.2] at factor
  have member : q ∈ columnWord n c := by
    change q ∈ (c.primeFactors ∩ ordinarySet (reference n)).sort (· ≥ ·)
    simpa only [Finset.mem_sort] using factor
  obtain ⟨tail,shape⟩ := column_shape large column
  have sorted : (columnWord n c).Pairwise (· ≥ ·) := Finset.pairwise_sort _ _
  rw [shape] at sorted member
  rcases List.mem_cons.mp member with rfl | tailMember
  · exact le_rfl
  · exact (List.pairwise_cons.mp sorted).1 q tailMember

private theorem peeled_member {n : ℕ} {A : Finset ℕ} {p v : ℕ}
    (hv : v ∈ peeled (quotientSet n A) leading p) :
    ∃ m ∈ A, v = (m/mark n m)/p ∧ leading (m/mark n m) = p := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
  obtain ⟨hq,read⟩ := mem_filter.mp hq
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hq
  exact ⟨m,hm,rfl,read⟩

theorem leading_prime_band {n : ℕ} {b lower upper : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    {A : Finset ℕ} (large : 3 ≤ cutoff n)
    (sub : A ⊆ witnessedTailColsAt n b terminal k false)
    (band : ∀ m ∈ A, lower ≤ log (leading (m/mark n m) : ℝ) ∧
      log (leading (m/mark n m) : ℝ) ≤ upper) :
    ∀ p ∈ leadingSet n A, p.Prime ∧ lower ≤ log (p : ℝ) ∧ log (p : ℝ) ≤ upper := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hq
  obtain ⟨tail,shape⟩ := column_shape large (sub hm)
  exact ⟨(witnessed_peel large (sub hm) shape).1,(band m hm).1,(band m hm).2⟩

/-- On one quotient interval and one leading-prime interval the same
smooth harmonic profile applies to the complete residual mass for
every actual witness column and every leading prime. -/
theorem peeled_mass_of_bound {n : ℕ} {b T α β leadBot leadTop c l B : ℝ}
    {terminal : ℕ → ℤ} {k : Cell} {A : Finset ℕ} {j : ℕ}
    (height : 1 ≤ logReference n) (bhi : b ≤ 0.467) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (sub : A ⊆ witnessedTailColsAt n b terminal k false)
    (tagged : ∀ m ∈ A, mark n m ≠ 1) (Tpos : 0 < T)
    (tagLow : ∀ m ∈ A, c*logReference n ≤ log (mark n m : ℝ))
    (leadLow : l*logReference n ≤ leadBot)
    (band : ∀ m ∈ A, leadBot ≤ log (leading (m/mark n m) : ℝ) ∧
      log (leading (m/mark n m) : ℝ) ≤ leadTop)
    (span : ∀ m ∈ A, α ≤ log ((m/mark n m : ℕ) : ℝ) ∧
      log ((m/mark n m : ℕ) : ℝ) ≤ β)
    (cap : min leadTop (((0.55-c-2*l)/3)*logReference n) ≤ log T)
    (mesh : (j : ℝ)/32*log T ≤ max 0 (α-leadTop))
    (bound : ∀ (R C : Finset ℕ) {a z : ℝ}, (∀ q∈R,q.Prime ∧ Odd q ∧ (q:ℝ) ≤ T) →
      0 < a → a ≤ z → log z-log a ≤ β-α → (j:ℝ)/32*log T ≤ log a →
      SmoothHarmonicProfile.Supported R C a z → (∑ v∈C,1/(v:ℝ)) ≤ B) :
    (∑ u ∈ quotientSet n A, 1/(u : ℝ)) ≤
      (∑ p ∈ leadingSet n A, 1/(p : ℝ))*B := by
  let Q := quotientSet n A
  let P := leadingSet n A
  let R := P.biUnion fun p => (peeled Q leading p).biUnion Nat.primeFactors
  let lower (p : ℕ) := exp (max 0 (α-log (p : ℝ)))
  let upper (p : ℕ) := exp (β-log (p : ℝ))
  have pData := leading_prime_band large sub band
  have divides (u : ℕ) (hu : u ∈ Q) : 0 < leading u ∧ leading u ∣ u := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hu
    obtain ⟨tail,shape⟩ := column_shape large (sub hm)
    have data := witnessed_peel large (sub hm) shape
    exact ⟨data.1.pos,⟨_,data.2.1.symm⟩⟩
  have remData (p v : ℕ) (hv : v ∈ peeled Q leading p) :
      Odd v ∧ Squarefree v ∧
        (∀ q ∈ v.primeFactors, q.Prime ∧ Odd q ∧ (q : ℝ) ≤ T) ∧
        max 0 (α-log (p : ℝ)) ≤ log (v : ℝ) ∧
        log (v : ℝ) ≤ β-log (p : ℝ) := by
    obtain ⟨m,hm,rfl,eq⟩ := peeled_member hv
    obtain ⟨tail,shape⟩ := column_shape large (sub hm)
    rw [eq] at shape
    obtain ⟨pp,mul,odd,square,factors⟩ := witnessed_peel large (sub hm) shape
    have vp : (0 : ℝ) < ((m/mark n m/p : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero square.ne_zero)
    have logRead : log (p : ℝ)+log ((m/mark n m/p : ℕ) : ℝ) =
        log ((m/mark n m : ℕ) : ℝ) := by
      rw [← log_mul (Nat.cast_ne_zero.mpr pp.ne_zero) vp.ne',← Nat.cast_mul,mul]
    have res (q : ℕ) (hq : q ∈ (m/mark n m/p).primeFactors) :
        q.Prime ∧ Odd q ∧ (q : ℝ) ≤ T := by
      cases tail with
      | nil => exact (List.not_mem_nil (factors q hq)).elim
      | cons r rest =>
        have pLow : l*logReference n ≤ log (p : ℝ) := by
          rw [←eq]
          exact leadLow.trans (band m hm).1
        have data := witnessed_peel_support height bhi large choices (sub hm)
          (tagged m hm) shape (tagLow m hm) pLow
        obtain ⟨prime,odd,less⟩ := data.2.2 q hq
        have sorted : (columnWord n m).Pairwise (· ≥ ·) := Finset.pairwise_sort _ _
        rw [shape] at sorted
        have qle : q ≤ p := (List.pairwise_cons.mp sorted).1 q (factors q hq)
        have pUp : log (p : ℝ) ≤ leadTop := by
          rw [←eq]
          exact (band m hm).2
        have qpos : (0 : ℝ) < q := Nat.cast_pos.mpr prime.pos
        have first : log (q : ℝ) ≤ leadTop :=
          (log_le_log qpos (by exact_mod_cast qle)).trans pUp
        have second : log (q : ℝ) ≤ ((0.55-c-2*l)/3)*logReference n := by
          simpa only [log_exp] using log_le_log qpos less
        exact ⟨prime,odd,(log_le_log_iff qpos Tpos).mp ((le_min first second).trans cap)⟩
    refine ⟨odd,square,res,max_le (log_natCast_nonneg _) ?_,?_⟩
    · linarith only [logRead,(span m hm).1]
    · linarith only [logRead,(span m hm).2]
  have primes (q : ℕ) (hq : q ∈ R) : q.Prime ∧ Odd q ∧ (q : ℝ) ≤ T := by
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp hq
    obtain ⟨v,hv,hq⟩ := mem_biUnion.mp hp
    exact (remData p v hv).2.2.1 q hq
  have bracket (p : ℕ) (hp : p ∈ P) :
      0 < lower p ∧ lower p ≤ upper p ∧ (j : ℝ)/32*log T ≤ log (lower p) ∧
        log (upper p)-log (lower p) ≤ β-α ∧
        SmoothHarmonicProfile.Supported R (peeled Q leading p) (lower p) (upper p) := by
    obtain ⟨u,hu,eq⟩ := mem_image.mp hp
    have hit : u/p ∈ peeled Q leading p :=
      mem_image_of_mem _ (mem_filter.mpr ⟨hu,eq⟩)
    have some := remData _ _ hit
    have lowerRead : log (lower p) = max 0 (α-log (p : ℝ)) := log_exp _
    have upperRead : log (upper p) = β-log (p : ℝ) := log_exp _
    refine ⟨exp_pos _,exp_le_exp.mpr (some.2.2.2.1.trans some.2.2.2.2),?_,?_,?_⟩
    · rw [lowerRead]
      exact mesh.trans (max_le_max le_rfl (sub_le_sub_left (pData p hp).2.2 _))
    · rw [lowerRead,upperRead]
      linarith only [le_max_right (0 : ℝ) (α-log (p : ℝ))]
    · intro v hv
      obtain ⟨odd,square,_,left,right⟩ := remData p v hv
      have vp : (0 : ℝ) < v := Nat.cast_pos.mpr (Nat.pos_of_ne_zero square.ne_zero)
      exact ⟨(le_log_iff_exp_le vp).mp left,(log_le_iff_le_exp vp).mp right,odd,square,
        fun q hq => mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr ⟨v,hv,hq⟩⟩⟩
  apply harmonic_of_peel leading (fun u hu => mem_image_of_mem _ hu) divides
  intro p hp
  obtain ⟨pos,order,low,wide,support⟩ := bracket p hp
  exact bound R _ primes pos order wide low support

theorem peeled_mass {n : ℕ} {b T α β leadBot leadTop c l : ℝ}
    {terminal : ℕ → ℤ} {k : Cell} {A : Finset ℕ} {j : ℕ}
    (height : 1 ≤ logReference n) (bhi : b ≤ 0.467) (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (sub : A ⊆ witnessedTailColsAt n b terminal k false)
    (tagged : ∀ m ∈ A, mark n m ≠ 1) (ht : (2 : ℝ)^44 ≤ T)
    (tagLow : ∀ m ∈ A, c*logReference n ≤ log (mark n m : ℝ))
    (leadLow : l*logReference n ≤ leadBot)
    (band : ∀ m ∈ A, leadBot ≤ log (leading (m/mark n m) : ℝ) ∧
      log (leading (m/mark n m) : ℝ) ≤ leadTop)
    (span : ∀ m ∈ A, α ≤ log ((m/mark n m : ℕ) : ℝ) ∧
      log ((m/mark n m : ℕ) : ℝ) ≤ β)
    (cap : min leadTop (((0.55-c-2*l)/3)*logReference n) ≤ log T)
    (mesh : (j : ℝ)/32*log T ≤ max 0 (α-leadTop)) :
    (∑ u ∈ quotientSet n A, 1/(u : ℝ)) ≤
      (∑ p ∈ leadingSet n A, 1/(p : ℝ))*(profile harmonic44 j*(1+(β-α)/2)) := by
  refine peeled_mass_of_bound height bhi large choices sub tagged ((by norm_num : (0:ℝ)<2^44).trans_le ht)
    tagLow leadLow band span cap mesh ?_
  intro R C a z primes a0 order wide low support
  have pay := harmonic_at44 ht R primes j a0 order low support
  unfold SmoothHarmonicProfile.mass at pay
  have w0 : 0 < SmoothHarmonicProfile.normalizedWidth a z := by
    unfold SmoothHarmonicProfile.normalizedWidth
    linarith only [log_le_log a0 order]
  exact ((div_le_iff₀ w0).mp pay).trans (mul_le_mul_of_nonneg_left
    (by unfold SmoothHarmonicProfile.normalizedWidth; linarith only [wide]) (profile_nonneg _ _))

#print axioms leading_prime_band
#print axioms peeled_mass
#print axioms peeled_mass_of_bound

end
end OppermannP2.NearActualPeelMass1000
