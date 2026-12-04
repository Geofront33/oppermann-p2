module

public import LegendreP2.BlockSieve
public import LegendreP2.Dyadic

@[expose] public section

namespace LegendreP2.DyadicMass
open Finset BlockSieve DoubleMark WeightedCertificate

/-- All prime divisors strictly smaller than the real cutoff. -/
noncomputable def primesBelow (z : ℝ) : Finset ℕ :=
  (Finset.range ⌈z⌉₊).filter Nat.Prime

theorem mem_primesBelow {z : ℝ} {p : ℕ} :
    p ∈ primesBelow z ↔ p.Prime ∧ (p:ℝ) < z := by
  simp [primesBelow, Nat.lt_ceil, and_comm]

theorem rough_iff {z : ℝ} {m : ℕ} :
    Rough (primesBelow z) m ↔ ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p := by
  constructor
  · intro h p hp hd
    by_contra! hlt
    exact h p (mem_primesBelow.mpr ⟨hp,hlt⟩) hd
  · intro h p hp hd
    obtain ⟨hpp,hz⟩ := mem_primesBelow.mp hp
    exact hz.not_ge (h _ hpp hd)

private theorem survivors_eq (n a : ℕ) : Dyadic.survivors n a =
    (WindowMass.interval n).filter (fun m => @decide (Rough (primesBelow (Dyadic.cutoff a)) m)
      (Classical.propDecidable _)) := by
  classical
  ext m
  simp [Dyadic.survivors,rough_iff]

/-- The base stored in the row is evaluated on the exact T(1,P) of
the prime prefix ending at its actual cutoff. -/
theorem actual_base (n a : ℕ) :
    (∑ m ∈ Dyadic.survivors n a, WindowMass.weight n m) =
      raw n 1 (primesBelow (Dyadic.cutoff a)) := by
  classical
  rw [survivors_eq,Finset.sum_filter]
  simp [raw, Survives]

private theorem charge_sum (Y : ℝ) (m : ℕ) :
    debit Y m = ∑ p ∈ m.primeFactors, max 0 (Y - score p) := by
  unfold debit
  rw [← List.sum_toFinset _ (List.nodup_dedup _)]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext p
  exact List.mem_toFinset.trans (List.mem_dedup.trans Nat.mem_primeFactors_iff_mem_primeFactorsList.symm)

/-- Candidate marks extend up to the end of the actual square; terms above
the logarithmic marking cutoff drop out because their coefficient is zero. -/
noncomputable def marks (n a : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range ((n+1)^2)).filter (fun p => p.Prime ∧ Dyadic.cutoff a ≤ p)

private theorem marked_survives {n a p m : ℕ} (hp : p ∈ marks n a) :
    Survives (primesBelow (Dyadic.cutoff a)) p m ↔
      p ∣ m ∧ Rough (primesBelow (Dyadic.cutoff a)) m := by
  classical
  obtain ⟨_,hp',hz⟩ := Finset.mem_filter.mp hp
  have hP : ∀ q ∈ primesBelow (Dyadic.cutoff a), q.Prime := fun _ h => (mem_primesBelow.mp h).1
  have hf : Rough (primesBelow (Dyadic.cutoff a)) p := by
    intro q hq hdiv
    obtain ⟨hq',hlt⟩ := mem_primesBelow.mp hq
    have he := (Nat.prime_dvd_prime_iff_eq hq' hp').mp hdiv
    exact (not_lt_of_ge hz) (he ▸ hlt)
  simpa [Survives, and_comm] using
    (survives_mul (P := primesBelow (Dyadic.cutoff a)) (d := 1) (a := p) (m := m)
      (by decide) hp'.pos hP hf)

/-- Double counting of the actual debit, including integers with repeated
prime factors. Each marked prime is charged only once. -/
theorem actual_debit (n a : ℕ) (Y : ℝ) :
    (∑ m ∈ Dyadic.survivors n a, WindowMass.weight n m * debit Y m) =
      ∑ p ∈ marks n a, (max 0 (Y-score p)) * raw n p (primesBelow (Dyadic.cutoff a)) := by
  classical
  rw [survivors_eq,Finset.sum_filter]
  simp_rw [raw, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases h : Rough (primesBelow (Dyadic.cutoff a)) m
  · simp only [h, decide_true, if_true,charge_sum]
    have pos := (Finset.mem_Ioo.mp hm).1
    have hm0 : m ≠ 0 := by omega
    have he : m.primeFactors = (marks n a).filter (fun p => p ∣ m) := by
      ext p
      constructor
      · intro hp
        obtain ⟨hpp, hpd,_⟩ := Nat.mem_primeFactors.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr ((Nat.le_of_dvd (by omega) hpd).trans_lt (Finset.mem_Ioo.mp hm).2),
           hpp,rough_iff.mp h _ hpp hpd⟩,hpd⟩
      · intro hp
        obtain ⟨hp,hpd⟩ := Finset.mem_filter.mp hp
        exact (Finset.mem_filter.mp hp).2.1.mem_primeFactors hpd hm0
    rw [he,Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [marked_survives hp]
    by_cases hpd : p ∣ m <;> simp [hpd,h,mul_comm]
  · simp only [h,decide_false,Bool.false_eq_true,if_false]
    symm
    exact Finset.sum_eq_zero fun p hp => by simp [marked_survives hp,h]


/-- A collection of disjoint marked pairs, allowing its cofactor threshold
and its rounded credit to differ by pair. All pairs are summed on the
actual integer interval, and the smaller prime is recovered from the integer. -/
theorem actual_refund {n a : ℕ} (hn : 1 ≤ n) (J Y : ℝ)
    (pairs : Finset (ℕ × ℕ)) (threshold credit : ℕ × ℕ → ℝ)
    (good : ∀ r ∈ pairs, r.1.Prime ∧ r.2.Prime ∧ r.1 < r.2 ∧
      Dyadic.cutoff a ≤ r.1 ∧ (r.1:ℝ) < threshold r ∧
      credit r ≤ max 0 (J-Y-(score r.1+score r.2))) :
    (∑ r ∈ pairs, credit r * raw n (r.1*r.2) (primesBelow (threshold r))) ≤
      ∑ m ∈ Dyadic.survivors n a, WindowMass.weight n m * refund J Y m := by
  classical
  rw [survivors_eq, Finset.sum_filter]
  simp_rw [raw, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro m hm
  have hm' : 1 < m := (Nat.one_le_pow 2 n hn).trans_lt (Finset.mem_Ioo.mp hm).1
  let valid (r : ℕ × ℕ) := Survives (primesBelow (threshold r)) (r.1*r.2) m
  let selected := pairs.filter valid
  have sel r (hr : r ∈ selected) := Finset.mem_filter.mp hr
  have least r (hr : r ∈ selected) : m.minFac = r.1 := by
    obtain ⟨hp,hq,hlt,_,hu,_⟩ := good r (sel r hr).1
    have hg : Survives (primesBelow (threshold r)) (r.1*r.2) m := (sel r hr).2
    exact (pair_forces_least hp hq hlt hg.1 (fun t ht htm =>
      by exact_mod_cast hu.trans_le (rough_iff.mp hg.2 t ht htm))).1
  have hrough r (hr : r ∈ selected) : Rough (primesBelow (Dyadic.cutoff a)) m := by
    apply rough_iff.mpr
    intro p hp hpd
    refine (good r (sel r hr).1).2.2.2.1.trans ?_
    rw [← least r hr]
    exact_mod_cast Nat.minFac_le_of_dvd hp.two_le hpd
  have rearr : (∑ r ∈ pairs, credit r * (if valid r then WindowMass.weight n m else 0)) =
        WindowMass.weight n m * ∑ r ∈ selected, credit r := by
    rw [Finset.mul_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    split_ifs <;> ring
  change (∑ r ∈ pairs, credit r * (if valid r then WindowMass.weight n m else 0)) ≤ _
  rw [rearr]
  by_cases h : Rough (primesBelow (Dyadic.cutoff a)) m
  · simp only [h,decide_true,if_true,refund_eq_prime_sum hm']
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (le_max_left ..) (Nat.cast_nonneg _))
    let g (q : ℕ) := max 0 (J-Y-(score m.minFac+score q))
    have hinj : Set.InjOn Prod.snd (↑selected : Set (ℕ×ℕ)) := by
      intro r hr u hu he
      exact Prod.ext ((least r hr).symm.trans (least u hu)) he
    have sub : selected.image Prod.snd ⊆ m.primeFactors.erase m.minFac := by
      intro q hq
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨_,hp,hlt,_,_,_⟩ := good r (sel r hr).1
      have hg : Survives (primesBelow (threshold r)) (r.1*r.2) m := (sel r hr).2
      rw [Finset.mem_erase,least r hr]
      exact ⟨hlt.ne', hp.mem_primeFactors ((dvd_mul_left _ _).trans hg.1) (by omega)⟩
    calc
      _ ≤ ∑ r ∈ selected, g r.2 := by
        apply Finset.sum_le_sum
        intro r hr
        simpa only [g,least r hr] using (good r (sel r hr).1).2.2.2.2.2
      _ = ∑ q ∈ selected.image Prod.snd, g q := (Finset.sum_image hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => le_max_left ..)
  · have he : selected = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun r hr => h (hrough r hr))
    simp [he,h]


/-- The exact interface from estimates on sieved multiples into a stored row.
The base, debit and pair estimates now all refer to the same cofactor sieve. -/
theorem rowEstimates_of_masses {n a b k B : ℕ} {M F : ℤ} (hn : 1 ≤ n)
    (scale : ℝ) (pairs : Finset (ℕ×ℕ)) (threshold credit : ℕ×ℕ → ℝ)
    (good : ∀ r ∈ pairs, r.1.Prime ∧ r.2.Prime ∧ r.1 < r.2 ∧
      Dyadic.cutoff a ≤ r.1 ∧ (r.1:ℝ) < threshold r ∧
      credit r ≤ max 0 ((b:ℝ)-Dyadic.Y a-(score r.1+score r.2)))
    (hs : 0 < scale)
    (hnorm : Real.sqrt (n^2+2*n : ℕ) ≤ (124*(Dyadic.Z a:ℝ)/400)*scale)
    (hbase : (B:ℝ)*scale ≤ (Dyadic.Q:ℝ)*raw n 1 (primesBelow (Dyadic.cutoff a)))
    (hmarks : (Dyadic.Q:ℝ)*(∑ p ∈ marks n a, max 0 ((Dyadic.Y a:ℝ) - score p) *
      raw n p (primesBelow (Dyadic.cutoff a))) ≤ (M:ℝ)*Dyadic.Y a*scale)
    (hpairs : (F:ℝ)*Dyadic.Y a*scale ≤ (Dyadic.Q:ℝ)*(∑ r ∈ pairs, credit r *
      raw n (r.1*r.2) (primesBelow (threshold r))))
    (hrow : (k:ℤ) ≤ ((B*Dyadic.L a b/Dyadic.Q:ℕ):ℤ)-M-(Dyadic.D a:ℤ)+F) :
    Dyadic.RowEstimates n a b k := by
  refine ⟨scale,B,M,F,hs,hnorm,?_,?_,?_,hrow⟩
  · rwa [actual_base]
  · rwa [actual_debit]
  · exact hpairs.trans (mul_le_mul_of_nonneg_left (actual_refund hn _ _ pairs threshold credit good)
      (Nat.cast_nonneg _))

end LegendreP2.DyadicMass
