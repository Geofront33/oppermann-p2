module

public import LegendreP2.DyadicBlockSeed

@[expose] public section

namespace LegendreP2.DyadicBlockMachine
open Finset FiniteSieve
abbrev Table := Bool → ℕ → ℕ

def scaled (t : Table) : Bounds := fun b i=>(t b i:ℚ)/S
def pmul (a b : ℕ) := (a*b+(S-1))/S

def partialNum (t : Table) (m : ℕ) (cap : Option ℕ) (s v : ℕ) (b : Bool) : ℕ→ℕ
  | 0 => t b s
  | j+1 => partialNum t m cap s v b j + pmul (t (FiniteSieve.flip b (j+1)) (s+(j+1)*v)) (ell m cap (j+1))

def candidate (t : Table) (m : ℕ) (cap : Option ℕ) (s v : ℕ) (b : Bool) (j : ℕ) :=
  pmul (partialNum t m cap s v b j + ell m cap (j+1)) (rhoNum m)

private theorem unit_pos : 0<(S:ℚ) := by norm_num [S]

theorem pmul_upper (a b : ℕ) : (a:ℚ)/S*((b:ℚ)/S)≤(pmul a b:ℚ)/S := by
  have he : (pmul a b)=Elementary.up (a*b) S := by
    change (a*b+(S-1))/S=(a*b+S-1)/S
    rw [Nat.add_sub_assoc (by decide : 1≤S)]
  have q : ((a*b:ℕ):ℚ)/S≤Elementary.up (a*b) S := by
    apply (div_le_iff₀ unit_pos).mpr
    exact_mod_cast (show a*b≤Elementary.up (a*b) S*S from by
      rw [Nat.mul_comm (Elementary.up _ _)]
      exact (ceilDiv_le_iff_le_mul (by decide : 0<S)).mp (le_refl ((a*b) ⌈/⌉ S)))
  rw [he]
  apply (le_div_iff₀ unit_pos).mpr
  calc
    _ = ((a*b:ℕ):ℚ)/S := by push_cast; field_simp
    _ ≤ _ := q

theorem ell_zero (m : ℕ) (cap : Option ℕ) : ell m cap 0=S := by
  cases cap <;> simp [ell,Elementary.enclose]

private theorem psum_bound (t : Table) (m : ℕ) (cap : Option ℕ) (s v : ℕ) (b : Bool) (j : ℕ) :
    (∑ i∈range (j+1), ((ell m cap i:ℚ)/S)*scaled t (FiniteSieve.flip b i) (s+i*v)) ≤
    (partialNum t m cap s v b j:ℚ)/S := by
  induction j with
  | zero => simp [partialNum,scaled,ell_zero,FiniteSieve.flip,unit_pos.ne']
  | succ j ih =>
    rw [sum_range_succ,partialNum,Nat.cast_add,add_div]
    exact add_le_add ih (by simpa only [scaled,mul_comm] using pmul_upper (t (FiniteSieve.flip b (j+1)) (s+(j+1)*v)) (ell m cap (j+1)))

theorem candidate_sound (t : Table) (m : ℕ) (cap : Option ℕ) (h s v j : ℕ) (b : Bool)
    (par : b=decide (Even j)) : cost (scaled t) (explicitCoeff m cap) h s v j ≤ (candidate t m cap s v b j:ℚ)/S := by
  have e (i : ℕ) : mixed (scaled t) s v j i=scaled t (FiniteSieve.flip b i) (s+i*v) := by
    rw [par]
    by_cases hj : Even j <;> by_cases hi : Even i <;> simp [mixed,FiniteSieve.flip,Nat.even_add,hj,hi]
  have ps := psum_bound t m cap s v b j
  unfold cost
  simp only [explicitCoeff,e]
  let z := (scaled t) (FiniteSieve.flip b (j+1)) (s+(j+1)*v)
  have tail := mul_le_mul_of_nonneg_left
    (min_le_left 1 (1-compensation h s v j+compensation h s v j*z))
    (show 0≤(ell m cap (j+1):ℚ)/S by positivity)
  rw [mul_one] at tail
  refine (mul_le_mul_of_nonneg_left (add_le_add ps tail) (by positivity)).trans ?_
  rw [←add_div,←Nat.cast_add]
  simpa only [candidate,mul_comm] using pmul_upper (partialNum t m cap s v b j+ell m cap (j+1)) (rhoNum m)

theorem parity_shift {j : ℕ} {b : Bool} (par : b=decide (Even j)) : ∃k,shift b k=j := by
  cases b with
  | false =>
    have h : ¬Even j := by simpa using par.symm
    obtain ⟨k,hk⟩:=Nat.not_even_iff_odd.mp h
    exact ⟨k,by simp [shift]; omega⟩
  | true =>
    have h : Even j := by simpa using par.symm
    obtain ⟨k,hk⟩:=h
    exact ⟨k,by simp [shift]; omega⟩

theorem integer_allowed {t : Table} {m : ℕ} {cap : Option ℕ} {h s v j : ℕ} {b : Bool}
    {U : ℚ} {P : ℕ} (par : b=decide (Even j)) (bound : candidate t m cap s v b j≤P) :
    allowed (scaled t) (explicitCoeff m cap) h v U b s ((P:ℚ)/S) := by
  obtain ⟨k,hk⟩ := parity_shift par
  exact Or.inr ⟨k,hk ▸ (candidate_sound t m cap h s v j b par).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr bound) unit_pos.le)⟩

end LegendreP2.DyadicBlockMachine
