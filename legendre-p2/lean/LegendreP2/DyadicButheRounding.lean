module

public import LegendreP2.DyadicButheMass

@[expose] public section

namespace LegendreP2.DyadicPrimeMass
open Finset DyadicBlockMachine
noncomputable section

def butheError (Q k : ℕ) := Elementary.up (13*Q) (k*2^(k/8))

def butheLower (Q k : ℕ) :=
  (((Q/k:ℕ):ℤ) - (Elementary.up Q (2*k^2):ℤ) - (butheError Q k:ℤ)).toNat

def butheUpper (Q k : ℕ) :=
  ((Elementary.up Q k:ℤ) - ((Q/(2*k^2):ℕ):ℤ) +
    (Elementary.up Q (3*k^3):ℤ) + (butheError Q k:ℤ)).toNat

private theorem floor_div (m n : ℕ) (hn : 0<n) : ((m/n:ℕ):ℝ) ≤ (m:ℝ)/n :=
  (le_div_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ)<n)).mpr (by exact_mod_cast Nat.div_mul_le_self m n)

/-- The integer endpoints enclose the true reciprocal mass in every eligible block,
with an arbitrary fixed-point unit. -/
theorem buthe_rounded (buthe : DusartReduction.ButheTheta2) (Q : ℕ) {k : ℕ}
    (start : 88≤k) (stop : k+1≤248) :
    (butheLower Q k:ℝ)≤Q*(∑p∈blockPrimes (k+1),(p:ℝ)⁻¹) ∧
    (Q:ℝ)*(∑p∈blockPrimes (k+1),(p:ℝ)⁻¹)≤butheUpper Q k := by
  have k0 : 0<k:=by omega
  have lo:=mul_le_mul_of_nonneg_left (buthe_block_bounds buthe start stop).1 (Nat.cast_nonneg Q)
  have hi:=mul_le_mul_of_nonneg_left (buthe_block_bounds buthe start stop).2 (Nat.cast_nonneg Q)
  have r:=coeff_up (13*Q) (k*2^(k/8)) (by positivity)
  have dL:=floor_div Q k k0
  have dU:=coeff_up Q k k0
  have sL:=floor_div Q (2*k^2) (by positivity)
  have sU:=coeff_up Q (2*k^2) (by positivity)
  have cU:=coeff_up Q (3*k^3) (by positivity)
  have non : 0≤(Q:ℝ)*(∑p∈blockPrimes (k+1),(p:ℝ)⁻¹) := by positivity
  have cast (i : ℤ) : (i.toNat:ℝ)=max (i:ℝ) 0 := by
    calc (i.toNat:ℝ) = ((i.toNat:ℤ):ℝ) := by norm_cast
         _ = _ := by rw [Int.toNat_eq_max];push_cast;rfl
  unfold butheLower butheUpper butheError
  rw [cast,cast]
  push_cast at r sL sU cU
  simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast]
  constructor
  · apply max_le _ non
    simp only [div_eq_mul_inv,mul_inv_rev,one_mul,inv_pow] at lo r sU dL ⊢
    linarith only [lo,r,sU,dL]
  · apply le_trans _ (le_max_left ..)
    simp only [div_eq_mul_inv,mul_inv_rev,one_mul,inv_pow] at hi r sL dU cU ⊢
    linarith only [hi,r,sL,dU,cU]

theorem smallest_in_block {k p : ℕ} (hp : p∈blockPrimes (k+1)) :
    2^min 50 (k/4)≤p := by
  have h: 2^k≤p^4 := by simpa only [Nat.add_sub_cancel] using (DyadicBlockMachine.mem_block.mp hp).2.1
  apply (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp
  rw [←pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0<2)
    ((Nat.mul_le_mul_right 4 (min_le_right 50 (k/4))).trans (Nat.div_mul_le_self k 4))).trans h

end
end LegendreP2.DyadicPrimeMass
