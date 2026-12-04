module

public import LegendreP2.Grid
public import LegendreP2.PrimeMass

@[expose] public section

namespace LegendreP2.MarkBuckets
open Cutpoints Elementary PrimeMass
noncomputable section

def suffix (f : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => max (f k) (suffix f (k+1) t)

def envelope (K : ℕ) (f : ℕ → ℕ) (k : ℕ) := suffix f k (K-k)

private theorem step {K k : ℕ} (f : ℕ → ℕ) (hk : k < K) :
    envelope K f k = max (f k) (envelope K f (k+1)) := by
  unfold envelope
  rw [show K-k = (K-(k+1))+1 by omega, suffix]

/-- The actual prime bin uses the half-open convention of the first volume. -/
def bucket (a b : ℕ) : Finset ℕ :=
  (Finset.range (⌊edge b⌋₊+1)).filter (fun p => p.Prime ∧ edge a ≤ p ∧ (p:ℝ) < edge b)

theorem bucket_eq (a b : ℕ) (ha : 128 < a) (hb : 128 < b) :
    bucket a b = (Finset.Ioc ⌊edge a⌋₊ ⌊edge b⌋₊).filter Nat.Prime := by
  ext p
  simp only [bucket,Finset.mem_filter,Finset.mem_range,Finset.mem_Ioc, Nat.lt_succ_iff]
  have hzero : 0 ≤ edge a := by unfold edge; positivity
  constructor
  · rintro ⟨hle,hp,hl,_⟩
    exact ⟨⟨(Nat.floor_lt hzero).mpr (lt_of_le_of_ne hl (no_endpoint_prime hp ha).symm), hle⟩, hp⟩
  · rintro ⟨⟨hl,hu⟩,hp⟩
    exact ⟨hu,hp,((Nat.floor_lt hzero).mp hl).le,
      lt_of_le_of_ne ((Nat.cast_le.mpr hu).trans (Nat.floor_le (by unfold edge; positivity)))
        (no_endpoint_prime hp hb)⟩

/-- The exact high-prime numerator calculated by verify_bonferroni_band.
    Inputs f(k) are per-bin charge ceilings in the program's fixed-point units. -/
def total (K : ℕ) (f : ℕ → ℕ) :=
  (∑ k ∈ Finset.range K, up (envelope K f k) (2816+k)) +
      up (400000*envelope K f 0) ((69*22)^3)

private theorem up_ge (a b : ℕ) (hb : 0 < b) :
    (a:ℝ)/b ≤ (up a b:ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb),mul_comm]
  exact_mod_cast (ceilDiv_le_iff_le_mul hb).mp (le_refl (a ⌈/⌉ b))

/-- The rounded total majorizes the charge from every actual prime ≥ 2^22 in
    these bins. The supremum and final ceil are taken exactly as in the C++. -/
theorem total_sound {C : ℝ} (hd : Dusart56 C) (K : ℕ) (f : ℕ → ℕ)
    (charge : ℕ → ℕ → ℝ)
    (hc : ∀ k < K, ∀ p ∈ bucket (2816+k) (2816+(k+1)), charge k p ≤ f k) :
    (∑ k ∈ Finset.range K, ∑ p ∈ bucket (2816+k) (2816+(k+1)), charge k p/p) ≤ total K f := by
  let w (k : ℕ) : ℝ := envelope K f k
  have E : edge 2816 = (2:ℝ)^22 := by norm_num [edge, show (2816:ℝ)/128 = (22:ℕ) by norm_num, Real.rpow_natCast]
  have hbase : (2278383:ℝ) ≤ edge (2816:ℕ) := by norm_num [E]
  have hw (k : ℕ) (hk : k < K) : w (k+1) ≤ w k := by
    dsimp [w]
    exact_mod_cast step f hk ▸ (le_max_right (f k) (envelope K f (k+1)))
  have mass := mark_upper hd 2816 K w (by decide) hbase (fun _ _ => Nat.cast_nonneg _) hw
  have lhs : (∑ k ∈ Finset.range K, ∑ p ∈ bucket (2816+k) (2816+(k+1)), charge k p/p) ≤
      ∑ k ∈ Finset.range K, w k * (∑ p ∈ (Finset.Ioc ⌊edge (2816+k:ℕ)⌋₊
        ⌊edge (2816+(k+1):ℕ)⌋₊).filter Nat.Prime, (1:ℝ)/p) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [←bucket_eq _ _ (by omega) (by omega), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    rw [←div_eq_mul_one_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have henv : f k ≤ envelope K f k := by rw [step f hk']; exact le_max_left .. 
    exact (hc k hk' p hp).trans (by dsimp [w]; exact_mod_cast henv)
  apply (lhs.trans mass).trans
  unfold total
  push_cast
  apply add_le_add
  · exact Finset.sum_le_sum fun k _ => by simpa [w] using up_ge (envelope K f k) (2816+k) (by omega)
  · have hd₁ : (22:ℝ)*0.69 ≤ Real.log (edge (2816:ℕ)) := by
      change (22:ℝ)*0.69 ≤ Real.log (edge 2816)
      rw [E, Real.log_pow]
      norm_num only [Nat.cast_ofNat]; linarith [Real.log_two_gt_d9]
    have hr : (2/5:ℝ)/(Real.log (edge (2816:ℕ)))^3 ≤ 400000/(69*22)^3 := by
      have he := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2/5) (by norm_num : 0 < (22*(0.69:ℝ))^3)
        (pow_le_pow_left₀ (by norm_num) hd₁ 3)
      exact he.trans (by norm_num)
    have hc' := mul_le_mul_of_nonneg_left hr (show 0 ≤ w 0 from Nat.cast_nonneg _)
    refine hc'.trans ?_
    rw [←mul_div_assoc, mul_comm]
    have h := up_ge (400000*envelope K f 0) ((69*22)^3) (by norm_num)
    push_cast at h
    norm_num [w] at h ⊢
    exact h

end
end LegendreP2.MarkBuckets
