import OppermannP2.Analytic.BrunSelberg.Interval
import OppermannP2.Analytic.HalfTentRectangle
import OppermannP2.SieveMass

/-! The Selberg upper sieve on the actual weighted cofactor lattice. -/

namespace OppermannP2.D8SameBitTriples

open Finset Nat Real LegendreP2 Sieve SelbergSieve BoundingSieve
open scoped Classical ArithmeticFunction ArithmeticFunction.zeta
open private intervalSieve errSum_weights from OppermannP2.Analytic.BrunSelberg.Interval

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 300000

private def points (n A q : ℕ) : Finset ℕ :=
  (range (A+2*halfRadius n)).filter fun k => q*k ∈ SieveMass.halfInterval n A

private theorem points_image {n A q : ℕ} (hq : 0 < q) :
    (points n A q).image (q*·) = (SieveMass.halfInterval n A).filter (q ∣ ·) := by
  ext m
  simp only [mem_image,mem_filter]
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨(mem_filter.mp hk).2,dvd_mul_right q k⟩
  · rintro ⟨hm,⟨k,rfl⟩⟩
    refine ⟨k,mem_filter.mpr ⟨mem_range.mpr ?_,hm⟩,rfl⟩
    exact (Nat.le_mul_of_pos_left k hq).trans_lt (mem_Ioo.mp hm).2

private theorem points_sum {n A q : ℕ} (hq : 0 < q) (f : ℕ → ℝ) :
    (∑ k∈points n A q, f k) =
      ∑ m∈SieveMass.halfInterval n A, if q ∣ m then f (m/q) else 0 := by
  rw [←sum_filter, ←points_image hq, sum_image (mul_right_injective₀ hq.ne').injOn]
  exact sum_congr rfl fun k _ => by rw [Nat.mul_div_cancel_left _ hq]

private def tentSieve (n A q D : ℕ) (hD : 1 ≤ D) : SelbergSieve :=
  { intervalSieve 0 0 D hD with
    support := points n A q
    weights := fun k => halfTent n A (q*k)
    weights_nonneg := fun _ => le_max_left _ _
    totalMass := (halfRadius n:ℝ)/q }

private theorem tentSieve_rem {n A q D d : ℕ} (hn : 2 ≤ n) (hq : 0 < q) (hD : 1 ≤ D) (hd : 0 < d) :
    |(tentSieve n A q D hD).toBoundingSieve.rem d| ≤ 1 := by
  let f (k : ℕ) := if d ∣ k then halfTent n A (q*k) else 0
  change |(∑ k∈points n A q, f k) - (tentSieve n A q D hD).nu d*((halfRadius n:ℝ)/q)| ≤ 1
  have hν : (tentSieve n A q D hD).nu d = (d:ℝ)⁻¹ := by
    simp [tentSieve,intervalSieve,ArithmeticFunction.zeta_apply_ne hd.ne']
  rw [points_sum hq,hν,←div_eq_inv_mul,div_div,←Nat.cast_mul]
  have rewrite : (∑ m∈SieveMass.halfInterval n A, if q ∣ m then f (m/q) else 0) =
      ∑ m∈SieveMass.halfInterval n A, if q*d ∣ m then halfTent n A m else 0 := by
    apply sum_congr rfl
    intro m _
    by_cases divides : q ∣ m
    · rw [ite_eq_left divides]
      simp only [f,Nat.mul_div_cancel' divides,Nat.dvd_div_iff_mul_dvd divides]
    · rw [ite_eq_right divides,ite_eq_right (fun h => divides ((dvd_mul_right q d).trans h))]
  rw [rewrite]
  exact (halfTent_discrepancy_bound (A:=A) hn (Nat.mul_pos hq hd)).trans (min_le_left _ _)

/-- Sieve a weighted cofactor lattice when the roughness cutoff exceeds the
largest prime in the Selberg sieve. -/
theorem selberg_cofactor_upper {n A q D : ℕ} (hn : 2 ≤ n) (hq : 0 < q) (hD : 1 ≤ D)
    {z : ℝ} (large : ∀ p : ℕ, p.Prime → p ≤ D^2 → (p:ℝ) < z) :
    SieveMass.cofactorMass n A q z ≤ ((halfRadius n:ℝ)/q)/Real.log ((D:ℝ)+1) + (D:ℝ)^2 := by
  let s := tentSieve n A q D hD
  have dom (k : ℕ) (hk : SieveMass.Rough z k) : s.prodPrimes.Coprime k := by
    by_contra h
    obtain ⟨p,hp,hpP,hpk⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact not_lt_of_ge (hk p hp hpk) (large p hp ((prime_dvd_primorial_iff _ _ hp).mp hpP))
  have sieve_eq : s.toBoundingSieve.siftedSum =
      ∑ m∈SieveMass.halfInterval n A,
        if q ∣ m then (if s.prodPrimes.Coprime (m/q) then halfTent n A m else 0) else 0 := by
    unfold BoundingSieve.siftedSum
    change (∑ k∈points n A q, if s.prodPrimes.Coprime k then halfTent n A (q*k) else 0) = _
    rw [points_sum hq]
    apply sum_congr rfl
    intro m _
    by_cases divides : q ∣ m
    · simp only [ite_eq_left divides,Nat.mul_div_cancel' divides]
    · simp only [ite_eq_right divides]
  have hP (p : ℕ) (hp : p.Prime) (hle : (p:ℝ) ≤ s.level) : p ∣ s.prodPrimes := by
    apply (prime_dvd_primorial_iff _ _ hp).mpr
    change (p:ℝ) ≤ (D:ℝ)^2 at hle
    exact_mod_cast hle
  have hden : Real.log ((D:ℝ)+1) ≤ s.selbergBoundingSum := by
    have sqrt_level : ⌊Real.sqrt s.level⌋₊ = D := by
      change ⌊Real.sqrt ((D:ℝ)^2)⌋₊ = D
      rw [Real.sqrt_sq (Nat.cast_nonneg _),Nat.floor_natCast]
    have lo := boundingSum_ge_sum s rfl hP
    rw [sqrt_level] at lo
    simp only [one_div] at lo
    exact (by exact_mod_cast Aux.log_add_one_le_sum_inv D :
      Real.log ((D:ℝ)+1) ≤ ∑ d∈Icc 1 D, (d:ℝ)⁻¹).trans lo
  have lpos : 0 < Real.log ((D:ℝ)+1) := Real.log_pos (by exact_mod_cast Nat.lt_succ_of_le hD)
  calc
    _ ≤ s.toBoundingSieve.siftedSum := by
      rw [sieve_eq]
      unfold SieveMass.cofactorMass
      apply sum_le_sum
      intro m _
      by_cases survives : SieveMass.Survives z q m
      · have cop := dom _ survives.2
        rw [ite_eq_left survives,ite_eq_left survives.1,ite_eq_left cop]
      · rw [ite_eq_right survives]
        split_ifs <;> first | exact le_max_left _ _ | exact le_rfl
    _ ≤ s.toBoundingSieve.totalMass*s.toBoundingSieve.mainSum s.selbergMuPlus +
        s.toBoundingSieve.errSum s.selbergMuPlus :=
      siftedSum_le_mainSum_errSum_of_UpperBoundSieve _ s.selbergUbSieve
    _ ≤ _ := by
      rw [s.selberg_bound_simple_mainSum,div_eq_mul_inv]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (by simpa only [one_div] using one_div_le_one_div_of_le lpos hden)
        (by change 0 ≤ (halfRadius n:ℝ)/q; positivity))
        (errSum_weights rfl (fun _ hd => tentSieve_rem hn hq hD hd))

#print axioms selberg_cofactor_upper

end
end OppermannP2.D8SameBitTriples
