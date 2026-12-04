import OppermannP2.Basic

/-! The square-divisor count from the Legendre proof, with its short-interval
main term evaluated at the actual half-window length. -/

namespace OppermannP2.SieveSquareLoss

/-- Two multiples of squares with the same positive cofactor cannot both lie
strictly between the same consecutive squares. -/
theorem same_cofactor {n d q r : ℕ} (hd : 0 < d)
    (hq : n^2 < d*q^2 ∧ d*q^2 < (n+1)^2)
    (hr : n^2 < d*r^2 ∧ d*r^2 < (n+1)^2) : q = r := by
  have separated : ∀ a b : ℕ, a < b → n^2 < d*a^2 → (n+1)^2 ≤ d*b^2 := by
    intro a b hab ha
    have hd' : d ≤ d^2 := by nlinarith [Nat.mul_le_mul_left d hd]
    have habsq : d*a^2 ≤ (d*a)^2 := by
      simpa [mul_pow] using Nat.mul_le_mul_right (a^2) hd'
    have hn : n < d*a := by
      by_contra! h
      exact (not_le_of_gt ha) (habsq.trans (Nat.pow_le_pow_left h 2))
    calc
      (n+1)^2 ≤ d*(a+1)^2 := by nlinarith
      _ ≤ d*b^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab 2)
  rcases lt_trichotomy q r with h | h | h
  · exact False.elim ((not_le_of_gt hr.2) (separated _ _ h hq.1))
  · exact h
  · exact False.elim ((not_le_of_gt hq.2) (separated _ _ h hr.1))

/-- Multiples in any translated interval of length `H` cost at most
the main term `H/d` plus one endpoint. -/
theorem multiples_bound {a H d : ℕ} (hd : 0 < d) (s : Finset ℕ)
    (hs : ∀ m ∈ s, a < m ∧ m ≤ a + H) :
    ((s.filter fun m => d ∣ m).card : ℝ) ≤ H / d + 1 := by
  let b := a + H
  have hab : a ≤ b := Nat.le_add_right a H
  have hc : (s.filter fun m => d ∣ m).card ≤ (Finset.Ioc (a/d) (b/d)).card := by
    apply Finset.card_le_card_of_injOn (fun m => m/d)
    · intro m hm
      obtain ⟨hmem, hdiv⟩ := Finset.mem_filter.mp hm
      obtain ⟨hl, hu⟩ := hs m hmem
      apply Finset.mem_Ioc.mpr
      exact ⟨(Nat.div_lt_iff_lt_mul hd).mpr (by rwa [Nat.div_mul_cancel hdiv]),
        Nat.div_le_div_right hu⟩
    · intro x hx y hy hxy
      simpa only [Nat.div_mul_cancel (Finset.mem_filter.mp hx).2,
        Nat.div_mul_cancel (Finset.mem_filter.mp hy).2] using congrArg (· * d) hxy
  rw [Nat.card_Ioc] at hc
  have hc' : ((s.filter fun m => d ∣ m).card : ℝ) ≤ ((b/d - a/d : ℕ) : ℝ) :=
    by exact_mod_cast hc
  rw [Nat.cast_sub (Nat.div_le_div_right hab)] at hc'
  have hu : ((b/d : ℕ) : ℝ) * d ≤ b := by exact_mod_cast Nat.div_mul_le_self b d
  have hl : (a:ℝ) < (((a/d : ℕ) : ℝ) + 1)*d := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (a/d))
  have hba : (b:ℝ) = (a:ℝ) + (H:ℝ) := by simp [b]
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  apply hc'.trans
  rw [← sub_le_iff_le_add, le_div_iff₀ hdr]
  nlinarith

private theorem reciprocal_squares {z t : ℕ} (hz : 2 ≤ z) :
    (∑ q ∈ Finset.Ico z t, 1 / (q:ℝ)^2) ≤ 1 / ((z:ℝ)-1) := by
  have hz' : (1:ℝ) < z := by exact_mod_cast (show 1 < z by omega)
  by_cases hzt : z ≤ t
  · have telescope : ∀ j, z ≤ j →
        (∑ q ∈ Finset.Ico z j, 1 / (q:ℝ)^2) ≤ 1 / ((z:ℝ)-1) - 1 / ((j:ℝ)-1) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Ico_succ_top hk]
        have hk' : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
        have hstep : 1 / (k:ℝ)^2 ≤ 1 / ((k:ℝ)-1) - 1 / (k:ℝ) := by
          have h₁ : 0 < (k:ℝ)-1 := by linarith
          have h₀ : (0:ℝ) < k := by linarith
          field_simp
          nlinarith
        push_cast
        rw [add_sub_cancel_right]
        linarith
    have ht' : (1:ℝ) < t := by exact_mod_cast (show 1 < t by omega)
    have ht0 : 0 ≤ 1 / ((t:ℝ)-1) := by positivity
    linarith [telescope t hzt]
  · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
    positivity

/-- This version even counts square divisors with a composite base `q`.
When `T` is the integer cube-root of `n²+2n`, its right-hand side is at
most the square-factor loss used by the weighted sieve. -/
theorem square_divisors_card {n a H z T : ℕ} (hz : 2 ≤ z) (hT : n^2+2*n < (T+1)^3)
    (s : Finset ℕ) (hI : ∀ m ∈ s, n^2 < m ∧ m < (n+1)^2)
    (hwindow : ∀ m ∈ s, a < m ∧ m ≤ a + H)
    (hbad : ∀ m ∈ s, ∃ q : ℕ, z ≤ q ∧ q^2 ∣ m) :
    (s.card : ℝ) ≤ H / ((z:ℝ)-1) + 2*T := by
  classical
  let small (q : ℕ) := s.filter fun m => q^2 ∣ m
  let large (d : ℕ) := s.filter fun m => ∃ q : ℕ, m = d*q^2
  let qs := Finset.Ico z (T+1)
  let ds := Finset.Icc 1 T
  have hs : ∀ m ∈ s, n^2 < m ∧ m ≤ n^2+2*n := by
    intro m hm
    exact ⟨(hI m hm).1, by nlinarith [(hI m hm).2]⟩
  have covered : s ⊆ (qs.biUnion small) ∪ (ds.biUnion large) := by
    intro m hm
    obtain ⟨q, hq, d, hmd⟩ := hbad m hm
    by_cases hqt : q ≤ T
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨q, Finset.mem_Ico.mpr ⟨hq, by omega⟩, Finset.mem_filter.mpr ⟨hm, by rw [hmd]; exact dvd_mul_right _ _⟩⟩)
    · have hd : 0 < d := by
        have := (hs m hm).1
        by_contra! h
        have : d = 0 := by omega
        simp [this] at hmd
        omega
      have hdT : d ≤ T := by
        by_contra! h
        have hcube : (T+1)^3 ≤ q^2*d := by
          simpa [pow_succ] using Nat.mul_le_mul (Nat.pow_le_pow_left (show T+1 ≤ q by omega) 2) h
        have hhi := (hs m hm).2
        omega
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨d, Finset.mem_Icc.mpr ⟨hd,hdT⟩, Finset.mem_filter.mpr ⟨hm, q, hmd.trans (mul_comm _ _)⟩⟩)
  have hc : s.card ≤ (∑ q ∈ qs, (small q).card) + ∑ d ∈ ds, (large d).card :=
    (Finset.card_le_card covered).trans <| (Finset.card_union_le _ _).trans <|
      Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
  have large_bound : (∑ d ∈ ds, (large d).card) ≤ T := by
    calc
      _ ≤ ∑ _d ∈ ds, 1 := by
        apply Finset.sum_le_sum
        intro d hd
        apply Finset.card_le_one.mpr
        intro a ha b hb
        obtain ⟨ha, q, hq⟩ := Finset.mem_filter.mp ha
        obtain ⟨hb, r, hr⟩ := Finset.mem_filter.mp hb
        have hh := same_cofactor (Finset.mem_Icc.mp hd).1 (hq ▸ hI a ha) (hr ▸ hI b hb)
        simp [hq, hr, hh]
      _ ≤ T := by simp [ds]
  have hsreal : (∑ q ∈ qs, ((small q).card : ℝ)) ≤ ∑ q ∈ qs, ((H:ℝ)/(q:ℝ)^2 + 1) := by
    apply Finset.sum_le_sum
    intro q hq
    have qp : q > 0 := by have := (Finset.mem_Ico.mp hq).1; omega
    simpa only [small, Nat.cast_pow] using multiples_bound (d:=q^2) (pow_pos qp 2) s hwindow
  have qcount : (qs.card : ℝ) ≤ T := by
    exact_mod_cast (show qs.card ≤ T by simp [qs]; omega)
  have recips := reciprocal_squares (t:=T+1) hz
  have hsum : (∑ q ∈ qs, (H:ℝ)/(q:ℝ)^2) =
      (H:ℝ) * (∑ q ∈ qs, 1/(q:ℝ)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [Finset.sum_add_distrib, hsum] at hsreal
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsreal
  have hbound := mul_le_mul_of_nonneg_left recips (Nat.cast_nonneg H)
  change _ ≤ (H:ℝ) * (1 / ((z:ℝ)-1)) at hbound
  have hfinal : (s.card:ℝ) ≤ (∑ q ∈ qs, ((small q).card:ℝ)) + T := by
    exact_mod_cast hc.trans (Nat.add_le_add_left large_bound _)
  change (H:ℝ)*(∑ q ∈ qs, 1/(q:ℝ)^2) ≤ _ at hbound
  rw [← mul_div_assoc, mul_one] at hbound
  linarith

/-- The real-threshold bound from the paper, for the actual nonsquarefree
rough integers in an open square interval. -/
theorem rough_nonsquarefree_card {n a H : ℕ} {z : ℝ} (hz : 1 < z) (s : Finset ℕ)
    (hI : ∀ m ∈ s, n^2 < m ∧ m < (n+1)^2)
    (hwindow : ∀ m ∈ s, a < m ∧ m ≤ a + H)
    (hrough : ∀ m ∈ s, ∀ p : ℕ, p.Prime → p ∣ m → z ≤ p)
    (hnonsq : ∀ m ∈ s, ¬Squarefree m) :
    (s.card : ℝ) ≤ H / (z-1) + 2 * ((n^2 + 2*n : ℕ) : ℝ) ^ (1/3 : ℝ) := by
  let X := n^2+2*n
  let root := (X:ℝ) ^ ((3:ℝ)⁻¹)
  let T := ⌊root⌋₊
  have hroot : 0 ≤ root := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hX : X < (T+1)^3 := by
    have hr : root < (T:ℝ)+1 := Nat.lt_floor_add_one _
    have hp : root^3 = (X:ℝ) :=
      Real.rpow_inv_natCast_pow (n:=3) (Nat.cast_nonneg _) (by decide)
    have h := pow_lt_pow_left₀ hr hroot (by decide : (3:ℕ) ≠ 0)
    rw [hp] at h
    exact_mod_cast h
  have hc := Nat.le_ceil z
  have hce : 2 ≤ ⌈z⌉₊ := by
    by_contra! h
    have hh : (⌈z⌉₊:ℝ) ≤ 1 := by exact_mod_cast (show ⌈z⌉₊ ≤ 1 by omega)
    linarith
  have hbad : ∀ m ∈ s, ∃ q : ℕ, ⌈z⌉₊ ≤ q ∧ q^2 ∣ m := by
    intro m hm
    have hn := hnonsq m hm
    rw [Nat.squarefree_iff_prime_squarefree] at hn
    push Not at hn
    obtain ⟨q, hprime, hdiv⟩ := hn
    exact ⟨q, Nat.ceil_le.mpr (hrough m hm q hprime ((dvd_mul_right q q).trans hdiv)),
      by simpa [pow_two] using hdiv⟩
  have hbound := square_divisors_card hce hX s hI hwindow hbad
  have hd : (H:ℝ) / ((⌈z⌉₊:ℝ)-1) ≤ H / (z-1) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have hT : (T:ℝ) ≤ root := Nat.floor_le hroot
  change _ ≤ _ + 2 * (X:ℝ) ^ (1/3 : ℝ)
  rw [one_div]
  change _ ≤ _ + 2*root
  linarith

end OppermannP2.SieveSquareLoss
