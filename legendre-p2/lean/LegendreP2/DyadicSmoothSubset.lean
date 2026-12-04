module

public import LegendreP2.DyadicSmoothTotal

@[expose] public section

namespace LegendreP2.DyadicSmooth
open Finset Real
noncomputable section

private theorem in_primes {x : ℝ} {p : ℕ} (pr : p.Prime) :
    p∈Nat.primesLE ⌊exp x⌋₊ ↔ log p≤x := by
  rw [Nat.mem_primesLE,Nat.le_floor_iff (exp_pos _).le,Real.log_le_iff_le_exp (Nat.cast_pos.mpr pr.pos)]
  simp [pr]

theorem subset_full {P : Finset ℕ} {τ W : ℝ} (dt : 0<τ) (ps : ∀p∈P,p.Prime)
    (top : ∀p∈P,log p≤τ*W) :
    (∑ p∈P,(log p/p)/τ) ≤ primeMass (exp (τ*W))/τ := by
  rw [←sum_div]
  apply div_le_div_of_nonneg_right _ dt.le
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun p hp => (in_primes (ps p hp)).mpr (top p hp)
  · intro p hp _
    have pr := (Nat.mem_primesLE.mp hp).2
    exact div_nonneg (log_nonneg (by exact_mod_cast pr.one_lt.le)) (Nat.cast_nonneg _)

theorem subset_tail {P : Finset ℕ} {τ W t : ℝ} (dt : 0<τ) (last : t≤W)
    (ps : ∀p∈P,p.Prime) (top : ∀p∈P,log p≤τ*W) :
    (∑ p∈P.filter (fun (q:ℕ) => τ*t<log q),(log p/p)/τ) ≤
    (primeMass (exp (τ*W))-primeMass (exp (τ*t)))/τ := by
  have sub : Nat.primesLE ⌊exp (τ*t)⌋₊ ⊆ Nat.primesLE ⌊exp (τ*W)⌋₊ := by
    intro p hp
    have pr := (Nat.mem_primesLE.mp hp).2
    exact (in_primes pr).mpr (((in_primes pr).mp hp).trans (mul_le_mul_of_nonneg_left last dt.le))
  rw [←sum_div]
  apply div_le_div_of_nonneg_right _ dt.le
  unfold primeMass
  rw [←sum_sdiff_eq_sub sub]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨mem,cut⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨(in_primes (ps p mem)).mpr (top p mem),fun h => cut.not_ge ((in_primes (ps p mem)).mp h)⟩
  · intro p hp _
    have pr := (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2
    exact div_nonneg (log_nonneg (by exact_mod_cast pr.one_lt.le)) (Nat.cast_nonneg _)

end
end LegendreP2.DyadicSmooth
