import OppermannP2.HalfTerminalQuadraticPrice

/-! Replace two signed roundings by a single directed coefficient and one unit. -/

namespace OppermannP2.HalfTerminalQuadratic

open LegendreP2.FiniteSieve

set_option Elab.async false

def directedTerm (Q factor den low high : ℕ) (x : ℤ) : ℤ :=
  ceilZ (x*(if 0≤x then (factor*high) ⌈/⌉ den else factor*low/den:ℕ)) Q+1

private theorem ceilZ_real (x : ℤ) (den : ℕ) : ceilZ x den=⌈(x:ℝ)/den⌉ := by
  have floor : ⌊-(x:ℝ)/(den:ℝ)⌋=(-x)/(den:ℤ) := by
    rw [Int.floor_div_natCast,←Int.cast_neg,Int.floor_intCast]
  rw [ceilZ,←floor,neg_div,Int.floor_neg,neg_neg]

theorem directedTerm_covers {Q factor den low high : ℕ} (hQ : 0<Q) (hden : 0<den)
    (fraction : factor≤den) (x : ℤ) :
    ceilZ ((factor:ℤ)*ceilZ (x*(if 0≤x then high else low:ℕ)) Q) den ≤
      directedTerm Q factor den low high x := by
  let weight := if 0≤x then high else low
  let wider := if 0≤x then (factor*high) ⌈/⌉ den else factor*low/den
  let base := ceilZ (x*weight) Q
  have den_pos : 0<(den:ℝ) := by exact_mod_cast hden
  have scale_nonnegative : 0≤(factor:ℝ)/den := by positivity
  have scale_le_one : (factor:ℝ)/den≤1 := (div_le_one den_pos).mpr (by exact_mod_cast fraction)
  have coefficient : (factor:ℝ)/den * ((x:ℝ)*weight) ≤ (x:ℝ)*wider := by
    rw [show (factor:ℝ)/den * ((x:ℝ)*weight) = (x:ℝ)*((factor:ℝ)/den*weight) by ring]
    by_cases sign : 0≤x
    · apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast sign)
      simp only [weight,wider,ite_eq_left sign,div_mul_eq_mul_div]
      apply (div_le_iff₀ den_pos).mpr
      have bound : factor*high ≤ den*((factor*high) ⌈/⌉ den) :=
        (ceilDiv_le_iff_le_mul hden).mp le_rfl
      exact_mod_cast (bound.trans_eq (Nat.mul_comm den _))
    · apply mul_le_mul_of_nonpos_left _ (by exact_mod_cast (le_of_not_ge sign))
      simp only [weight,wider,ite_eq_right sign,div_mul_eq_mul_div]
      apply (le_div_iff₀ den_pos).mpr
      exact_mod_cast Nat.div_mul_le_self (factor*low) den
  have rounded : (base:ℝ) ≤ (x:ℝ)*weight/Q+1 := by
    unfold base
    rw [ceilZ_real,Int.cast_mul,Int.cast_natCast]
    exact (Int.ceil_lt_add_one _).le
  change ceilZ ((factor:ℤ)*base) den ≤ ceilZ (x*wider) Q+1
  rw [ceilZ_real,Int.ceil_le]
  push_cast
  calc
    (factor:ℝ)*(base:ℝ)/den = (factor:ℝ)/den*(base:ℝ) := by ring
    _ ≤ (factor:ℝ)/den*((x:ℝ)*weight/Q+1) :=
      mul_le_mul_of_nonneg_left rounded scale_nonnegative
    _ = ((factor:ℝ)/den*((x:ℝ)*weight))/Q+(factor:ℝ)/den := by ring
    _ ≤ (x:ℝ)*wider/Q+1 := add_le_add (div_le_div_of_nonneg_right coefficient (by positivity)) scale_le_one
    _ ≤ (ceilZ (x*wider) Q:ℝ)+1 := by
      have bound := ceilZ_bound (x*wider) hQ
      simp only [Int.cast_mul,Int.cast_natCast] at bound
      exact add_le_add bound le_rfl

#print axioms directedTerm_covers

end OppermannP2.HalfTerminalQuadratic
