module

public import LegendreP2.Elementary
public import LegendreP2.Cutpoints

@[expose] public section

namespace LegendreP2.Grid
open Cutpoints Elementary

def Q : ℕ := 2^43

def roots : ℕ → ℕ × ℕ
  | 0 => (2*Q,2*Q)
  | j+1 =>
    let (l,h) := roots j
    let a := (h*Q).sqrt
    ((l*Q).sqrt, a + if a*a<h*Q then 1 else 0)

def cell : ℕ → ℕ × ℕ
  | 0 => (Q,Q)
  | j+1 =>
    let (l,h) := cell j
    (l*(roots 7).1/Q, up (h*(roots 7).2) Q)

private theorem gridCertificate : ∀ j : Fin 128,
    (cell j).1^128 ≤ Q^128*2^(j:ℕ) ∧ Q^128*2^(j:ℕ) ≤ (cell j).2^128 ∧
      (cell j).2 ≤ 2*Q := by decide +kernel

theorem cell_bounds {j : ℕ} (hj : j < 128) :
    ((cell j).1:ℝ) ≤ Q*edge j ∧ (Q:ℝ)*edge j ≤ (cell j).2 ∧ (cell j).2 ≤ 2*Q := by
  rcases gridCertificate ⟨j,hj⟩ with ⟨hl,hu,hh⟩
  have he : (edge j)^128 = (2:ℝ)^j := by
    rw [edge, ←Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have eqn : ((Q:ℝ)*edge j)^128 = (Q:ℝ)^128 * (2:ℝ)^j := by rw [mul_pow, he]
  have pos : 0 ≤ (Q:ℝ)*edge j := by unfold edge; positivity
  refine ⟨?_,?_,hh⟩
  · apply le_of_pow_le_pow_left₀ (n := 128) (by decide) pos
    rw [eqn]; exact_mod_cast hl
  · apply le_of_pow_le_pow_left₀ (n := 128) (by decide) (Nat.cast_nonneg _)
    rw [eqn]; exact_mod_cast hu

/-- Signed score offset in units of 1/128. Integer division and remainder
    are Euclidean, matching the normalized quotient in Grid::upper. -/
def upper (z : ℤ) :=
  let k := z/128
  let h := (cell ((z%128).toNat)).2
  if 0≤k then h*2^k.toNat
  else if 44≤(-k).toNat then 1 else up h (2^(-k).toNat)

private theorem split_edge (z : ℤ) :
    edge (z:ℝ) = (2:ℝ)^(z/128) * edge (((z%128).toNat:ℕ):ℝ) := by
  have hr : 0 ≤ z%128 := Int.emod_nonneg _ (by decide)
  have hz := Int.emod_add_mul_ediv z 128
  have expEq : (z:ℝ)/128 = ((z/128:ℤ):ℝ)+ ((z%128).toNat:ℝ)/128 := by
    rw [←Int.cast_natCast, Int.toNat_of_nonneg hr]
    have hh : ((z%128:ℤ):ℝ) + 128*((z/128:ℤ):ℝ) = z := by exact_mod_cast hz
    linarith
  unfold edge
  rw [expEq, Real.rpow_add (by norm_num), Real.rpow_intCast]

theorem upper_bound (z : ℤ) : (Q:ℝ)*edge (z:ℝ) ≤ upper z := by
  let k := z/128
  let j := (z%128).toNat
  have hj : j < 128 := by dsimp [j]; omega
  obtain ⟨_,bound,cap⟩ := cell_bounds hj
  rw [split_edge]
  change (Q:ℝ)*((2:ℝ)^k*edge j) ≤ _
  rw [show (Q:ℝ)*((2:ℝ)^k*edge j) = ((Q:ℝ)*edge j)*(2:ℝ)^k by ring]
  have aux := mul_le_mul_of_nonneg_right bound (show (0:ℝ) ≤ 2^k by positivity)
  apply aux.trans
  change ((cell j).2:ℝ)*2^k ≤ ((if 0≤k then (cell j).2*2^k.toNat
    else if 44≤(-k).toNat then 1 else up (cell j).2 (2^(-k).toNat)):ℕ)
  by_cases hk : 0 ≤ k
  · rw [if_pos hk]; push_cast
    rw [←Int.toNat_of_nonneg hk, zpow_natCast]; simp [max_eq_left hk]
  · rw [if_neg hk]
    have hn : 0 ≤ -k := by omega
    have e : (2:ℝ)^k = 1 / (2:ℝ)^(-k).toNat := by
      conv_lhs => rw [show k = -(-k).toNat by omega, zpow_neg, zpow_natCast]
      rw [one_div]
    rw [e, ←div_eq_mul_one_div]
    by_cases hh : 44 ≤ (-k).toNat
    · rw [if_pos hh, Nat.cast_one, div_le_iff₀ (by positivity), one_mul]
      have cap' : (cell j).2 ≤ 2^44 := cap
      exact_mod_cast cap'.trans (Nat.pow_le_pow_right (by decide) hh)
    · rw [if_neg hh]
      have hd : 0 < 2^(-k).toNat := Nat.two_pow_pos _
      have h := (ceilDiv_le_iff_le_mul hd).mp (le_refl ((cell j).2 ⌈/⌉ (2^(-k).toNat)))
      rw [div_le_iff₀ (by positivity),mul_comm]
      exact_mod_cast h

/-- Certify that an assigned positive 32-bit prime lies below its score edge. -/
def scoreOK (p v : ℕ) : Bool :=
  decide (31*128 ≤ v ∨ p*Q ≤ (cell (v%128)).1*2^(v/128))

theorem score_upper {p v : ℕ} (hp : p ≤ 2^31) (h : scoreOK p v = true) : (p:ℝ) ≤ edge v := by
  have hpos : (0:ℝ) < Q := by norm_num [Q]
  rcases of_decide_eq_true h with hlarge | hsmall
  · have hx : (31:ℝ) ≤ (v:ℝ)/128 := by
      apply (le_div_iff₀ (by norm_num)).mpr; exact_mod_cast hlarge
    have e := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hx
    exact (by exact_mod_cast hp : (p:ℝ) ≤ (2:ℝ)^31).trans (by simpa [edge] using e)
  · obtain ⟨hl,_,_⟩ := cell_bounds (Nat.mod_lt v (by decide : 0 < 128))
    have hz : edge v = edge (v%128 : ℕ) * (2:ℝ)^(v/128) := by
      have he : (v:ℝ)/128 = (v%128:ℕ)/ (128:ℝ)+(v/128:ℕ) := by
        have q : ((v%128:ℕ):ℝ)+128*((v/128:ℕ):ℝ) = v := by exact_mod_cast Nat.mod_add_div v 128
        linarith
      unfold edge; rw [he, Real.rpow_add (by norm_num), Real.rpow_natCast]
    have b := mul_le_mul_of_nonneg_right hl (show (0:ℝ) ≤ 2^(v/128) by positivity)
    rw [hz]
    apply le_of_mul_le_mul_left (a := (Q:ℝ)) _ hpos
    have h' : (p:ℝ)*Q ≤ (cell (v%128)).1 * (2:ℝ)^(v/128) := by exact_mod_cast hsmall
    linarith only [b,h']

end LegendreP2.Grid
