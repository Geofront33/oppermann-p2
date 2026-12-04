module

public import LegendreP2.Cutpoints
public import LegendreP2.Elementary

@[expose] public section

namespace LegendreP2.ImplicitBlock
open Cutpoints Elementary
noncomputable section

def pad (u : ℕ) := (u+11999)/12000
def denom (u : ℕ) := 2^min 40 ((u-pad u)/128)
def low (Q u v : ℕ) :=
  Q*(v-u)/u - up (Q*(v-u)^2) (2*u^2) - (if u=3200 then 0 else up Q (denom u))
def high (Q u v : ℕ) := up (Q*(v-u)) u + up Q (denom v)

private theorem denom_pos (u : ℕ) : 0 < denom u := by unfold denom; positivity

private theorem ceil_bound (a b : ℕ) (hb : 0 < b) :
    (a:ℝ)/b ≤ (up a b:ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hb : (0:ℝ) < b)).mpr
  have h := (ceilDiv_le_iff_le_mul hb).mp (le_refl (a ⌈/⌉ b))
  rw [mul_comm]
  exact_mod_cast h

private theorem floor_bound (a b : ℕ) (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b := by
  apply (le_div_iff₀ (by exact_mod_cast hb : (0:ℝ) < b)).mpr
  exact_mod_cast Nat.div_mul_le_self a b

private theorem nat_sub_bound {a b : ℕ} {z : ℝ} (hz : 0 ≤ z) (h : (a:ℝ)-b ≤ z) :
    ((a-b:ℕ):ℝ) ≤ z := by
  by_cases hab : b ≤ a
  · simpa [Nat.cast_sub hab] using h
  · simpa [Nat.sub_eq_zero_of_le (by omega : a ≤ b)] using hz

/-- Outward-rounded powers in the implementation lie below the actual cut. -/
theorem denom_le_cut {C : ℝ} (hd : Dusart56 C) {u : ℕ} (hu : u=3200 ∨ 3208 ≤ u) :
    denom u ≤ cut (2^25) (target u) := by
  rcases hu with rfl | hu
  · norm_num [denom, pad, target]
  have hb : pad u ≤ u := by unfold pad; omega
  have ha : 3200 ≤ u-pad u := by unfold pad; omega
  have hs : u ≤ 12000 * pad u := by unfold pad; omega
  have hr := (locate_score (v := (u:ℝ)) (b := (pad u:ℝ)) hd
    (by exact_mod_cast ha) (by exact_mod_cast (by omega : 0 < u))
    ((div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : u ≤ pad u*12000)))).1
  have hden : (denom u:ℝ) ≤ edge ((u:ℝ)-pad u) := by
    unfold denom edge
    push_cast
    rw [←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [←Nat.cast_sub hb]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (by simpa using floor_bound (u-pad u) 128 (by decide))
  exact_mod_cast hden.trans hr.le

/-- First-order integer enclosure, on the same grid and with the same
    truncation of the end corrections as reciprocal_mass_block. -/
theorem rounded_mass {C : ℝ} (hd : Dusart56 C) {Q u v : ℕ} (hu : u=3200 ∨ 3208 ≤ u)
    (hgap : u+8 ≤ v) :
    let S := ∑ p ∈ block u v, (p:ℝ)⁻¹
    (low Q u v:ℝ) ≤ Q*S ∧ Q*S ≤ (high Q u v:ℝ) := by
  dsimp only
  have h₀ : 3200 ≤ u := by omega
  have h₁ : u ≤ v := by omega
  have h₂ : 3208 ≤ v := by omega
  have upos : 0 < u := by omega
  let X := denom u
  let Y := denom v
  have hx : 0 < X := denom_pos u
  have hy : 0 < Y := denom_pos v
  have h := block_mass_bounds (u := (u:ℝ)) (v := (v:ℝ)) (X := (X:ℝ)) (Y := (Y:ℝ))
    (by exact_mod_cast h₀) (by exact_mod_cast h₁)
    (by exact_mod_cast hx) (by exact_mod_cast hy)
    (by exact_mod_cast denom_le_cut hd hu) (by exact_mod_cast denom_le_cut hd (Or.inr h₂))
  simp only [one_div] at h
  let S := ∑ p ∈ block u v, (p:ℝ)⁻¹
  have spos : 0 ≤ (Q:ℝ)*S := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun p _ => by positivity)
  change (low Q u v:ℝ) ≤ (Q:ℝ)*S ∧ (Q:ℝ)*S ≤ (high Q u v:ℝ)
  have hf := floor_bound (Q*(v-u)) u upos
  have hc := ceil_bound (Q*(v-u)^2) (2*u^2) (by positivity)
  have ht := ceil_bound (Q*(v-u)) u upos
  have hX := ceil_bound Q X hx
  have hY := ceil_bound Q Y hy
  push_cast [Nat.cast_sub h₁] at hf hc ht
  have mulQ := mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg Q : (0:ℝ) ≤ Q)
  have mulQ' := mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg Q : (0:ℝ) ≤ Q)
  have castiff : (u:ℝ)=3200 ↔ u=3200 := by exact_mod_cast Iff.rfl
  rw [if_congr castiff rfl rfl] at mulQ
  change _ ≤ (Q:ℝ)*S at mulQ
  change (Q:ℝ)*S ≤ _ at mulQ'
  have qterm : (Q:ℝ) * (((v:ℝ)-u)/u)^2/2 = (Q:ℝ)*((v:ℝ)-u)^2/(2*(u:ℝ)^2) := by ring
  rw [mul_sub, mul_sub, ←mul_div_assoc, ←mul_div_assoc, qterm] at mulQ
  rw [mul_add, ←mul_div_assoc, ←div_eq_mul_inv] at mulQ'
  constructor
  · unfold low
    apply nat_sub_bound spos
    let c := if u=3200 then 0 else up Q X
    change ((Q*(v-u)/u - up (Q*(v-u)^2) (2*u^2):ℕ):ℝ) - (c:ℝ) ≤ (Q:ℝ)*S
    apply (sub_le_iff_le_add).mpr
    apply nat_sub_bound (add_nonneg spos (Nat.cast_nonneg _))
    dsimp [c]
    by_cases hu' : u=3200
    · simp only [if_pos hu', Nat.cast_zero, add_zero, mul_zero, sub_zero] at mulQ ⊢
      linear_combination hf + hc + mulQ
    · simp only [if_neg hu'] at mulQ ⊢
      rw [←div_eq_mul_inv] at mulQ
      linear_combination hf + hc + mulQ + hX
  · unfold high; push_cast
    linear_combination ht + hY + mulQ'

/-- Every integer coefficient delivered by the implicit block algorithm
    encloses the actual reciprocal-prime elementary symmetric sum. -/
theorem coefficients {C : ℝ} (hd : Dusart56 C) {Q u v : ℕ} (hq : 0 < Q)
    (hu : u=3200 ∨ 3208 ≤ u) (hgap : u+8 ≤ v) (j : ℕ) :
    let bounds := enclose Q (denom u) (low Q u v) (high Q u v) j
    (bounds.1:ℝ) ≤ Q*BlockSieve.coeff (block u v) j ∧
      Q*BlockSieve.coeff (block u v) j ≤ (bounds.2:ℝ) := by
  have mass := rounded_mass (Q := Q) hd hu hgap
  exact reciprocal_enclose (block u v) hq (denom_pos u)
    (fun p hp => (denom_le_cut hd hu).trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le)
    mass.1 mass.2 j

end
end LegendreP2.ImplicitBlock
