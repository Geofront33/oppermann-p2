module

public import LegendreP2.Audit

@[expose] public section

namespace LegendreP2.WindowMass

def interval (n : ℕ) := Finset.Ioo (n^2) ((n+1)^2)

noncomputable def rawTent (n : ℕ) (m : ℤ) : ℝ :=
  max 0 ((n : ℝ) - |(m : ℝ) - ((n : ℝ)^2+n)|)

noncomputable def weight (n m : ℕ) := rawTent n m / n

private theorem rawTent_zero {n : ℕ} {m : ℤ}
    (h : ¬ ((n:ℤ)^2 < m ∧ m < ((n:ℤ)+1)^2)) : rawTent n m = 0 := by
  unfold rawTent
  apply max_eq_left
  by_cases hl : (n:ℤ)^2 < m
  · have hr : ((n:ℤ)+1)^2 ≤ m := le_of_not_gt (fun h' => h ⟨hl,h'⟩)
    have hr' : ((n:ℝ)+1)^2 ≤ (m:ℝ) := by exact_mod_cast hr
    linarith [le_abs_self ((m:ℝ)-((n:ℝ)^2+n))]
  · have hl' : (m:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast le_of_not_gt hl
    linarith [neg_le_abs ((m:ℝ)-((n:ℝ)^2+n))]

/-- The lattice sum in the discrepancy formula is exactly the finite sum over
    multiples of d in the strict square interval, with the manuscript's center. -/
theorem divisor_mass {n d : ℕ} (hd : 0 < d) :
    (∑ m ∈ interval n, if d ∣ m then weight n m else 0) =
      latticeTent n d (-((n:ℝ)^2+n)) / n := by
  classical
  let f : ℤ → ℝ := fun m => if (d:ℤ) ∣ m then rawTent n m else 0
  have hd' : (d:ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hinj : Function.Injective (fun k : ℤ => (d:ℤ)*k) :=
    fun _ _ h => mul_left_cancel₀ hd' h
  have hs : Function.support f ⊆ Set.range (fun k : ℤ => (d:ℤ)*k) := by
    intro k hk
    by_contra h
    have hn : ¬ (d:ℤ) ∣ k := fun ⟨a,ha⟩ => h ⟨a,ha.symm⟩
    exact hk (by simp [f, hn])
  have hsn : Function.support f ⊆ Set.range (fun m : ℕ => (m:ℤ)) := by
    intro k hk
    refine ⟨k.toNat, Int.toNat_of_nonneg ?_⟩
    by_contra! hn
    have hz := rawTent_zero (n := n) (m := k) (fun h => (not_lt_of_ge (le_trans hn.le (sq_nonneg (n:ℤ)))) h.1)
    exact hk (by simp [f,hz])
  have hout (m : ℕ) (hm : m ∉ interval n) : f m = 0 := by
    have h' : ¬ ((n:ℤ)^2 < m ∧ (m:ℤ) < ((n:ℤ)+1)^2) := by
      intro ⟨a,b⟩; exact hm (Finset.mem_Ioo.mpr ⟨by exact_mod_cast a, by exact_mod_cast b⟩)
    simp [f,rawTent_zero h']
  have he : latticeTent n d (-((n:ℝ)^2+n)) = ∑ m ∈ interval n, f m := by
    calc
      _ = ∑' k : ℤ, f ((d:ℤ)*k) := by
        unfold latticeTent
        apply tsum_congr
        intro k
        simp [f, rawTent, mul_comm, sub_eq_add_neg]
      _ = ∑' k : ℤ, f k := hinj.tsum_eq hs
      _ = ∑' m : ℕ, f m := (Nat.cast_injective (R := ℤ) |>.tsum_eq hsn).symm
      _ = _ := tsum_eq_sum hout
  rw [he, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  by_cases h : d ∣ m <;> simp [f, weight, h, Int.natCast_dvd_natCast]

/-- Pointwise lower-sieve coefficients produce a lower bound for the actual
    mass in each square interval, with the direct support-moment error. -/
theorem lower_sieve_mass {n : ℕ} (hn : 0 < n) (D : Finset ℕ)
    (pos : ∀ d ∈ D, 0 < d) (c b : ℕ → ℝ)
    (minor : ∀ m ∈ interval n, (∑ d ∈ D, if d ∣ m then c d else 0) ≤ b m) :
    (∑ d ∈ D, c d * (n/d)) - (∑ d ∈ D, |c d| * d) / (4*n) ≤
      ∑ m ∈ interval n, weight n m * b m := by
  classical
  let center := -((n:ℝ)^2+n)
  have hd := latticeTent_modulus_sum (A := n) (by exact_mod_cast hn) center D pos c
  simp_rw [mul_sub] at hd
  rw [Finset.sum_sub_distrib, abs_le] at hd
  have minor' := Finset.sum_le_sum (s := interval n) (fun m hm =>
    mul_le_mul_of_nonneg_left (minor m hm)
      (div_nonneg (le_max_left _ _) (Nat.cast_nonneg n) : 0 ≤ weight n m))
  calc
    _ ≤ ∑ d ∈ D, c d * (latticeTent n d center / n) := by linarith only [hd.1]
    _ = ∑ d ∈ D, ∑ m ∈ interval n, weight n m * (if d ∣ m then c d else 0) := by
      apply Finset.sum_congr rfl
      intro d hD
      rw [← divisor_mass (n := n) (pos d hD), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _; split_ifs <;> ring
    _ = _ := ?_
    _ ≤ _ := minor'
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum, weight]

end LegendreP2.WindowMass
