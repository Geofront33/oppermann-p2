import OppermannP2.SievePointwise

/-! Double-count the actual half-window D9 terms using cofactor masses,
following the Legendre proof's dyadic mass decomposition. -/

namespace OppermannP2.SieveMass
open SievePointwise

def halfInterval (n a : ℕ) : Finset ℕ :=
  Finset.Ioo a (a + 2 * halfRadius n)

def Rough (z : ℝ) (m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p

def Survives (z : ℝ) (d m : ℕ) : Prop :=
  d ∣ m ∧ Rough z (m/d)

/-- Unnormalized mass of half-tent points divisible by `d` whose cofactor
is free of primes strictly below `z`. -/
noncomputable def cofactorMass (n a d : ℕ) (z : ℝ) : ℝ := by
  classical
  exact ∑ m ∈ halfInterval n a, if Survives z d m then halfTent n a m else 0

/-- The normalization for the actual unsigned raw cofactor table. -/
noncomputable def normalizedCofactorMass (n a d : ℕ) (z : ℝ) : ℝ :=
  (d:ℝ) / halfRadius n * cofactorMass n a d z

@[simp] theorem halfSupport_eq (n a : ℕ) (z : ℝ) :
    halfSupport n a z = (by classical exact (halfInterval n a).filter (Rough z)) := by
  classical
  rfl

theorem cofactorMass_nonneg (n a d : ℕ) (z : ℝ) : 0 ≤ cofactorMass n a d z := by
  unfold cofactorMass
  apply Finset.sum_nonneg
  intro m _
  split_ifs
  · exact le_max_left _ _
  · rfl

private theorem cofactorMass_le_of_survives (n a d : ℕ) {z t : ℝ}
    (implies : ∀ m ∈ halfInterval n a, Survives t d m → Survives z d m) :
    cofactorMass n a d t ≤ cofactorMass n a d z := by
  classical
  unfold cofactorMass
  apply Finset.sum_le_sum
  intro m hm
  by_cases ht : Survives t d m
  · simp [ht, implies m hm ht]
  · simp only [ht, ite_false]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl

theorem cofactorMass_antitone (n a d : ℕ) {z t : ℝ} (hz : z ≤ t) :
    cofactorMass n a d t ≤ cofactorMass n a d z :=
  cofactorMass_le_of_survives n a d
    (fun _ _ ht => ⟨ht.1, fun p hp hd => hz.trans (ht.2 p hp hd)⟩)

theorem actual_base (n a : ℕ) (z : ℝ) :
    (∑ m ∈ halfSupport n a z, halfTent n a m) = cofactorMass n a 1 z := by
  classical
  rw [halfSupport_eq, Finset.sum_filter]
  simp [cofactorMass, Survives]

private theorem debit_eq_prime_sum (Y : ℝ) (m : ℕ) :
    debit Y m = ∑ p ∈ m.primeFactors, max 0 (Y - score p) := by
  unfold debit
  rw [← List.sum_toFinset _ (List.nodup_dedup _)]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext p
  exact List.mem_toFinset.trans (List.mem_dedup.trans Nat.mem_primeFactors_iff_mem_primeFactorsList.symm)

/-- The possible single marks for the actual integer window. -/
noncomputable def marks (n a : ℕ) (z : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (a + 2 * halfRadius n)).filter (fun p => p.Prime ∧ z ≤ p)

private theorem marked_survives {n a p m : ℕ} {z : ℝ} (hp : p ∈ marks n a z) :
    Survives z p m ↔ p ∣ m ∧ Rough z m := by
  obtain ⟨_, hp', hz⟩ := Finset.mem_filter.mp hp
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨hd, ?_⟩
    intro q hq hqd
    rw [← Nat.div_mul_cancel hd] at hqd
    rcases hq.dvd_mul.mp hqd with hcofactor | hprime
    · exact h q hq hcofactor
    · exact (Nat.prime_dvd_prime_iff_eq hq hp').mp hprime ▸ hz
  · rintro ⟨hd, h⟩
    refine ⟨hd, ?_⟩
    intro q hq hqd
    apply h q hq
    exact hqd.trans ⟨p, (Nat.div_mul_cancel hd).symm⟩

/-- The D9 marked debit equals the sum of weighted marked cofactor masses.
Each distinct prime divisor contributes exactly one marked term. -/
theorem actual_debit (n a : ℕ) (z Y : ℝ) :
    (∑ m ∈ halfSupport n a z, halfTent n a m * debit Y m) =
      ∑ p ∈ marks n a z, max 0 (Y - score p) * cofactorMass n a p z := by
  classical
  rw [halfSupport_eq, Finset.sum_filter]
  simp_rw [cofactorMass, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases h : Rough z m
  · simp only [h, ite_true, debit_eq_prime_sum]
    have inside := Finset.mem_Ioo.mp hm
    have hm0 : m ≠ 0 := by omega
    have he : m.primeFactors = (marks n a z).filter (fun p => p ∣ m) := by
      ext p
      constructor
      · intro hp
        obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr ((Nat.le_of_dvd (by omega) hpd).trans_lt inside.2),
            hpp, h _ hpp hpd⟩, hpd⟩
      · intro hp
        obtain ⟨hp, hpd⟩ := Finset.mem_filter.mp hp
        exact (Finset.mem_filter.mp hp).2.1.mem_primeFactors hpd hm0
    rw [he, Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [marked_survives hp]
    by_cases hpd : p ∣ m <;> simp [hpd, h, mul_comm]
  · simp only [h, ite_false]
    symm
    exact Finset.sum_eq_zero fun p hp => by simp [marked_survives hp, h]

/-- The sum over admissible distinct marked pairs fits under the D9 refund.
Each pair may use its own cofactor cutoff and rounded credit. -/
theorem actual_refund {n a : ℕ} (ha : 1 ≤ a) (z J Y : ℝ)
    (pairs : Finset (ℕ × ℕ)) (threshold credit : ℕ × ℕ → ℝ)
    (good : ∀ r ∈ pairs, r.1.Prime ∧ r.2.Prime ∧ r.1 < r.2 ∧
      z ≤ r.1 ∧ (r.1:ℝ) < threshold r ∧ credit r ≤ max 0 (J-Y-(score r.1+score r.2))) :
    (∑ r ∈ pairs, credit r * cofactorMass n a (r.1*r.2) (threshold r)) ≤
      ∑ m ∈ halfSupport n a z, halfTent n a m * refund J Y m := by
  classical
  rw [halfSupport_eq, Finset.sum_filter]
  simp_rw [cofactorMass, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro m hm
  have hm' : 1 < m := ha.trans_lt (Finset.mem_Ioo.mp hm).1
  let valid (r : ℕ × ℕ) := Survives (threshold r) (r.1*r.2) m
  let selected := pairs.filter valid
  have sel r (hr : r ∈ selected) := Finset.mem_filter.mp hr
  have least r (hr : r ∈ selected) : m.minFac = r.1 := by
    obtain ⟨hp, hq, hlt, _, hu, _⟩ := good r (sel r hr).1
    have hg : Survives (threshold r) (r.1*r.2) m := (sel r hr).2
    exact (pair_forces_least hp hq hlt hg.1 (fun t ht htm =>
      by exact_mod_cast hu.trans_le (hg.2 t ht htm))).1
  have hrough r (hr : r ∈ selected) : Rough z m := by
    intro p hp hpd
    refine (good r (sel r hr).1).2.2.2.1.trans ?_
    rw [← least r hr]
    exact_mod_cast Nat.minFac_le_of_dvd hp.two_le hpd
  have rearr : (∑ r ∈ pairs, credit r * (if valid r then halfTent n a m else 0)) =
        halfTent n a m * ∑ r ∈ selected, credit r := by
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    split_ifs <;> ring
  change (∑ r ∈ pairs, credit r * (if valid r then halfTent n a m else 0)) ≤ _
  rw [rearr]
  by_cases h : Rough z m
  · simp only [h, ite_true, refund_eq_prime_sum hm']
    apply mul_le_mul_of_nonneg_left _ (le_max_left _ _)
    let g (q : ℕ) := max 0 (J-Y-(score m.minFac+score q))
    have hinj : Set.InjOn Prod.snd (↑selected : Set (ℕ×ℕ)) := by
      intro r hr u hu he
      exact Prod.ext ((least r hr).symm.trans (least u hu)) he
    have sub : selected.image Prod.snd ⊆ m.primeFactors.erase m.minFac := by
      intro q hq
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨_,hp,hlt,_,_,_⟩ := good r (sel r hr).1
      have hg : Survives (threshold r) (r.1*r.2) m := (sel r hr).2
      rw [Finset.mem_erase,least r hr]
      exact ⟨hlt.ne', hp.mem_primeFactors ((dvd_mul_left _ _).trans hg.1) hm'.pos.ne'⟩
    calc
      _ ≤ ∑ r ∈ selected, g r.2 := by
        apply Finset.sum_le_sum
        intro r hr
        simpa only [g,least r hr] using (good r (sel r hr).1).2.2.2.2.2
      _ = ∑ q ∈ selected.image Prod.snd, g q := (Finset.sum_image hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => le_max_left ..)
  · have he : selected = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun r hr => h (hrough r hr))
    simp [he, h]

/-- The same maximal credit for a physical pair regardless of the mesh
or the auxiliary cutoff used to obtain a lower bound. -/
noncomputable def pairRefundMass (n a : ℕ) (J Y : ℝ) (r : ℕ × ℕ) : ℝ :=
  max 0 (J-Y-(score r.1+score r.2)) * cofactorMass n a (r.1*r.2) ((r.1:ℝ)+1)

theorem pairRefund_bound (n a : ℕ) (J Y t c : ℝ) (r : ℕ × ℕ)
    (past : (r.1:ℝ) < t) (credit : c ≤ max 0 (J-Y-(score r.1+score r.2))) :
    c * cofactorMass n a (r.1*r.2) t ≤ pairRefundMass n a J Y r := by
  apply le_trans (mul_le_mul_of_nonneg_right credit (cofactorMass_nonneg ..))
  apply mul_le_mul_of_nonneg_left _ (le_max_left ..)
  apply cofactorMass_le_of_survives
  intro m _ hm
  refine ⟨hm.1, ?_⟩
  intro p hp hd
  have h : r.1 < p := by exact_mod_cast past.trans_le (hm.2 p hp hd)
  exact_mod_cast Nat.succ_le_of_lt h

/-- The replay can take the stronger of two lower bounds inside each
common prime rectangle and sum those maxima. -/
theorem actual_refund_by_boxes {ι : Type*} [DecidableEq ι] {n a : ℕ} (ha : 1 ≤ a)
    (z J Y : ℝ) (boxes : Finset ι) (pairs : Finset (ℕ×ℕ)) (box : ℕ×ℕ → ι)
    (inside : ∀ r ∈ pairs, box r ∈ boxes)
    (good : ∀ r ∈ pairs, r.1.Prime ∧ r.2.Prime ∧ r.1 < r.2 ∧ z ≤ r.1)
    (fine coarse : ι → ℝ)
    (fine_bound : ∀ i ∈ boxes, fine i ≤ ∑ r ∈ pairs with box r = i, pairRefundMass n a J Y r)
    (coarse_bound : ∀ i ∈ boxes, coarse i ≤ ∑ r ∈ pairs with box r = i, pairRefundMass n a J Y r) :
    (∑ i ∈ boxes, max (fine i) (coarse i)) ≤
      ∑ m ∈ halfSupport n a z, halfTent n a m * refund J Y m := by
  have merged := Finset.sum_le_sum (s := boxes)
    (fun i hi => max_le (fine_bound i hi) (coarse_bound i hi))
  rw [Finset.sum_fiberwise_of_maps_to inside] at merged
  refine merged.trans (actual_refund ha z J Y pairs (fun r => (r.1:ℝ)+1)
    (fun r => max 0 (J-Y-(score r.1+score r.2))) ?_)
  intro r hr
  obtain ⟨hp,hq,lt,cut⟩ := good r hr
  exact ⟨hp,hq,lt,cut,by linarith,le_rfl⟩

/-- A prime on the second axis and its sieve divisor are uniquely
recoverable from their product when no such prime divides the divisor. -/
theorem pairProduct_injective {P D : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime) (excluded : ∀ p ∈ P, ∀ d ∈ D, ¬p ∣ d) :
    Set.InjOn (fun r : ℕ × ℕ => r.1*r.2) (↑(P ×ˢ D) : Set (ℕ × ℕ)) := by
  intro r hr s hs eq
  obtain ⟨hrp, hrd⟩ := Finset.mem_product.mp hr
  obtain ⟨hsp, hsd⟩ := Finset.mem_product.mp hs
  have hp := primes _ hrp
  have hq := primes _ hsp
  change r.1*r.2 = s.1*s.2 at eq
  have hd : r.1 ∣ s.1*s.2 := eq ▸ dvd_mul_right r.1 r.2
  have hprime : r.1 = s.1 := (Nat.prime_dvd_prime_iff_eq hp hq).mp
    ((hp.dvd_mul.mp hd).resolve_right (excluded _ hrp _ hsd))
  have hfactor : r.2 = s.2 := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    simpa only [hprime] using eq
  exact Prod.ext hprime hfactor

/-- Provide the D9 components from bounds on the same cofactor mass.
The square loss is calculated by the actual quarter-height integer ceiling. -/
noncomputable def halfComponents_of_masses {n left anchor Z Q B L : ℕ} {M F : ℤ}
    {J Y scale : ℝ} (hn : 1 ≤ n) (ha : 1 ≤ left) (hZ : 4 ≤ Z)
    (hQ : 0 < Q) (hs : 0 < scale) (hl : 0 ≤ 3*Y-J) (hl' : 3*Y-J ≤ Y)
    (height : 2^anchor ≤ (n^2+2*n)^4)
    (normal : Real.sqrt ((n^2+2*n : ℕ):ℝ) ≤ (31:ℝ)/50 * Z * scale)
    (initial : (L:ℝ)*Y ≤ (Q:ℝ)*(3*Y-J))
    (pairs : Finset (ℕ × ℕ)) (threshold credit : ℕ × ℕ → ℝ)
    (good : let z := (2:ℝ)^((Z:ℝ)/4)
      ∀ r ∈ pairs, r.1.Prime ∧ r.2.Prime ∧ r.1 < r.2 ∧ z ≤ r.1 ∧
        (r.1:ℝ) < threshold r ∧ credit r ≤ max 0 (J-Y-(score r.1+score r.2)))
    (base : (B:ℝ)*scale ≤ (Q:ℝ)*cofactorMass n left 1 ((2:ℝ)^((Z:ℝ)/4)))
    (marked : let z := (2:ℝ)^((Z:ℝ)/4)
      (Q:ℝ)*(∑ p ∈ marks n left z, max 0 (Y-score p)*cofactorMass n left p z) ≤ (M:ℝ)*Y*scale)
    (refunds : (F:ℝ)*Y*scale ≤
      (Q:ℝ)*(∑ r ∈ pairs, credit r*cofactorMass n left (r.1*r.2) (threshold r)))
    (margin : (0:ℤ) < ((B*L/Q:ℕ):ℤ) - M - (dyadicSquareDebit anchor Z Q:ℤ) + F) :
    HalfComponents n left ((2:ℝ)^((Z:ℝ)/4)) J Y scale where
  Q := Q
  B := B
  L := L
  M := M
  F := F
  D := dyadicSquareDebit anchor Z Q
  q_pos := hQ
  scale_pos := hs
  initial := initial
  base := by rwa [actual_base]
  marks := by rwa [actual_debit]
  pairs := refunds.trans <| mul_le_mul_of_nonneg_left
    (actual_refund ha _ _ _ pairs threshold credit good) (Nat.cast_nonneg _)
  squares := dyadic_square_debit_sound hn hZ hl hl' height normal
  margin := margin

end OppermannP2.SieveMass
