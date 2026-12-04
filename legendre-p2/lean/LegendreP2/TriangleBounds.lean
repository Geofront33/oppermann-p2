module

public import LegendreP2.Elementary
public import LegendreP2.FiniteTriangle

@[expose] public section

namespace LegendreP2.FiniteTriangle
open Elementary

/-- The four integer candidates used by the full-period branch of errors(x).
The returned pair is the upper and the absolute lower error. -/
def candidates (Q T k v : ℕ) : ℕ×ℕ :=
  (max (up Q (4*(k+1)*(k+2)))
    (if 0<k ∧ v*(2*k+1) ≤ k*T then up Q (4*k*(k+1)) else up (v*(T-v)) Q),
   max (up Q ((2*k+3)^2))
    (if 2*v ≤ T then up Q ((2*k+1)^2) else up ((T-v)^2) Q))

def errors (Q x : ℕ) : ℕ×ℕ :=
  if x ≤ Q/4096 then (up (x*x) Q, up (x*x) Q)
  else let T := 2*x; candidates Q T (Q/T) (Q%T)

theorem up_real (a b : ℕ) (hb : 0 < b) : (a:ℝ)/b ≤ up a b := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h : a ≤ b*up a b := (ceilDiv_le_iff_le_mul hb).mp (le_refl (a ⌈/⌉ b))
  exact_mod_cast (by simpa only [mul_comm] using h : a ≤ up a b*b)

/-- The exact ordinate at the left boundary and the two available peaks
are rounded in the safe direction by the C++ integer formulas. -/
theorem candidates_sound {Q T k v : ℕ} (hQ : 0 < Q) (hT : 0 < T) (hv : v < T)
    (hdiv : k*T+v = Q) :
    (Q:ℝ)*upperEnvelope k ((v:ℝ)/T) ≤ (candidates Q T k v).1 ∧
    (Q:ℝ)*lowerEnvelope k ((v:ℝ)/T) ≤ (candidates Q T k v).2 := by
  have qpos : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have tpos : 0 < (T:ℝ) := by exact_mod_cast hT
  have hv' : (v:ℝ) < T := by exact_mod_cast hv
  have hdiv' : (k:ℝ)*T+v = Q := by exact_mod_cast hdiv
  have hfrac : (k:ℝ) + (v:ℝ)/T = Q/T := by field_simp; linarith
  have upperTest : (v:ℝ)/T*(2*k+1) ≤ k ↔ v*(2*k+1) ≤ k*T := by
    rw [div_mul_eq_mul_div, div_le_iff₀ tpos]
    exact_mod_cast Iff.rfl
  have lowerTest : 2*((v:ℝ)/T) ≤ 1 ↔ 2*v ≤ T := by
    rw [← mul_div_assoc,div_le_iff₀ tpos,one_mul]
    exact_mod_cast Iff.rfl
  have upperEndpoint : (Q:ℝ)*upper k ((v:ℝ)/T) = ((v*(T-v):ℕ):ℝ)/Q := by
    rw [upper,hfrac,Nat.cast_mul,Nat.cast_sub hv.le]
    field_simp
  have lowerEndpoint (h : ¬ 2*v ≤ T) :
      (Q:ℝ)*lower k ((v:ℝ)/T) = (((T-v)^2:ℕ):ℝ)/Q := by
    have hh : ¬2*((v:ℝ)/T) ≤ 1 := fun h' => h (lowerTest.mp h')
    rw [lower,hfrac, min_eq_right (by linarith),Nat.cast_pow,Nat.cast_sub hv.le]
    field_simp
  constructor
  · simp only [upperEnvelope,candidates,Nat.cast_max,mul_max_of_nonneg _ _ qpos.le]
    apply max_le_max
    · simpa only [← mul_div_assoc, mul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using up_real Q (4*(k+1)*(k+2)) (by positivity)
    · by_cases hk : 0<k ∧ v*(2*k+1) ≤ k*T
      · rw [if_pos hk, if_pos ⟨hk.1,upperTest.mpr hk.2⟩]
        have hk' := hk.1
        simpa only [← mul_div_assoc, mul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using up_real Q (4*k*(k+1)) (by positivity)
      · rw [if_neg hk, if_neg (fun hh => hk ⟨hh.1,upperTest.mp hh.2⟩),upperEndpoint]
        exact up_real _ _ hQ
  · simp only [lowerEnvelope,candidates,Nat.cast_max,mul_max_of_nonneg _ _ qpos.le]
    apply max_le_max
    · have hc : (((2*k+3)^2:ℕ):ℝ) = (2*(k:ℝ)+3)^2 := by exact_mod_cast rfl
      rw [← mul_div_assoc,mul_one,←hc]; exact up_real _ _ (by positivity)
    · by_cases h : 2*v ≤ T
      · rw [if_pos h,if_pos (lowerTest.mpr h)]
        have hc : (((2*k+1)^2:ℕ):ℝ) = (2*(k:ℝ)+1)^2 := by exact_mod_cast rfl
        rw [← mul_div_assoc,mul_one,←hc]; exact up_real _ _ (by positivity)
      · rw [if_neg h, if_neg (fun hh => h (lowerTest.mp hh)), lowerEndpoint h]
        exact up_real _ _ hQ

/-- Complete verifier contract. A fixed-point input x enclosing Q*d/H
returns valid upper bounds on both signed errors of the actual square. -/
theorem errors_sound (n : ℕ) {d Q x : ℕ} (hd : 0 < d) (hQ : 0 < Q)
    (hx : (d:ℝ)/H n ≤ (x:ℝ)/Q) :
    (Q:ℝ) * error n d ≤ (errors Q x).1 ∧ -(Q:ℝ) * error n d ≤ (errors Q x).2 := by
  have qpos : (0:ℝ)<Q := by exact_mod_cast hQ
  have hH : 0 < H n := by unfold H; positivity
  have dpos : (0:ℝ)<d := by exact_mod_cast hd
  have xq := (div_pos dpos hH).trans_le hx
  have xpos : (0:ℝ)<x := (div_pos_iff_of_pos_right qpos).mp xq
  by_cases hsmall : x ≤ Q/4096
  · rw [errors,if_pos hsmall]
    have h := (small_modulus n hd).trans (pow_le_pow_left₀ (div_nonneg dpos.le hH.le) hx 2)
    have h' : (Q:ℝ)*|error n d| ≤ up (x*x) Q := by
      calc
        _ ≤ (Q:ℝ)*((x:ℝ)/Q)^2 := mul_le_mul_of_nonneg_left h qpos.le
        _ = ((x*x:ℕ):ℝ)/Q := by push_cast; field_simp
        _ ≤ _ := up_real _ _ hQ
    constructor
    · exact (mul_le_mul_of_nonneg_left (le_abs_self _) qpos.le).trans h'
    · simpa only [mul_neg,neg_mul] using
        (mul_le_mul_of_nonneg_left (neg_le_abs (error n d)) qpos.le).trans h'
  · let T := 2*x
    have tpos : (0:ℕ)<T := by dsimp [T]; exact Nat.mul_pos (by decide) (by exact_mod_cast xpos)
    have ht : (0:ℝ)<T := by exact_mod_cast tpos
    let k := Q/T
    let v := Q%T
    have hv := Nat.mod_lt Q tpos
    have divEq : k*T+v = Q := Nat.div_add_mod' Q T
    have hdiv : (k:ℝ)*T+v = Q := by exact_mod_cast divEq
    have he : (k:ℝ) + (v:ℝ)/T = Q/T := by field_simp; linarith
    have hu : (v:ℝ)/T < 1 := (div_lt_one ht).mpr (by exact_mod_cast hv)
    have hbase : (k:ℝ) + (v:ℝ)/T ≤ radius n/d := by
      rw [he,div_le_div_iff₀ ht dpos]
      have hx' := (div_le_div_iff₀ hH qpos).mp hx
      dsimp [T,radius]; push_cast; linarith only [hx']
    have ⟨hlo,hhi⟩ := uniform_modulus_bounds n hd (k:=k) (u:=(v:ℝ)/T)
      (div_nonneg (Nat.cast_nonneg _) ht.le) hu (he ▸ div_pos qpos ht) hbase
    have hdg := candidates_sound hQ tpos hv divEq
    change (Q:ℝ)*error n d ≤ (if x ≤ Q/4096 then _ else candidates Q T k v).1 ∧ _
    rw [show errors Q x = candidates Q T k v by simp [errors,hsmall,T,k,v],if_neg hsmall]
    exact ⟨(mul_le_mul_of_nonneg_left hhi qpos.le).trans hdg.1,
      by simpa only [mul_neg,neg_mul] using
        (mul_le_mul_of_nonneg_left (show -error n d ≤ _ by linarith only [hlo]) qpos.le).trans hdg.2⟩

end LegendreP2.FiniteTriangle
