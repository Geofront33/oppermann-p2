module

public import LegendreP2.DyadicBlockCoefficients

@[expose] public section

namespace LegendreP2.DyadicBlockMachine
open Finset BlockSieve

theorem first_prefix : prefixPrimes 14={2,3,5,7,11} := by
  ext p
  rw [mem_prefix]
  by_cases small : p≤11
  · interval_cases p <;> decide
  · have l : 12^4≤p^4 := Nat.pow_le_pow_left (by omega) 4
    have h : ¬p^4<2^14 := by omega
    simp [h]; omega

theorem length_lower {n k : ℕ} (h : 2^(2*k)≤n^2+2*n) : 2^k≤n := by
  rw [Nat.mul_comm 2 k,pow_mul] at h
  by_contra! lt
  have q := Nat.pow_le_pow_left (by omega : n+1≤2^k) 2
  nlinarith

def dNum (k s : ℕ) := Grid.upper (32*((s:ℤ)-4*(k:ℤ)))
def errNum (k s : ℕ) := Elementary.up (8316*dNum k s^2) S
def seedNum (k : ℕ) (b : Bool) (s : ℕ) :=
  if b then min (errNum k s) (5*(S+dNum k s)) else min S (errNum k s)

theorem dNum_bound {n d s k : ℕ} (len : 2^k≤n) (hs : Scored d s) :
    (d:ℝ)/n≤(dNum k s:ℝ)/S := by
  have two : (0:ℝ)<2 := by norm_num
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr ((Nat.two_pow_pos k).trans_le len)
  have lb : (2:ℝ)^k≤n := by exact_mod_cast len
  have d0 : (d:ℝ)≤(2:ℝ)^((s:ℝ)/4) := by
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.rpow_nonneg two.le _) (by decide : 4≠0)).mp
    rw [←Real.rpow_mul_natCast two.le,show (s:ℝ)/4*(4:ℕ)=s by push_cast; ring, Real.rpow_natCast]
    exact_mod_cast hs.2
  have grid := Grid.upper_bound (32*((s:ℤ)-4*(k:ℤ)))
  have eq : Cutpoints.edge ((32*((s:ℤ)-4*(k:ℤ)):ℤ):ℝ) =
      (2:ℝ)^((s:ℝ)/4)/(2:ℝ)^k := by
    unfold Cutpoints.edge
    rw [←Real.rpow_natCast 2 k,←Real.rpow_sub (by norm_num)]
    congr 1; push_cast; ring
  rw [eq] at grid
  apply (div_le_div₀ (Real.rpow_nonneg (by norm_num) _) d0 (by positivity) lb).trans
  apply (le_div_iff₀ (by norm_num [S] : 0<(S:ℝ))).mpr
  simpa only [S,Grid.Q,dNum,mul_comm] using grid

private theorem raw_empty {n d : ℕ} (P : Finset ℕ) : raw n d P ≤ raw n d ∅ := by
  apply sum_le_sum; intro m hm
  by_cases h : Survives P d m
  · have h0 : Survives ∅ d m := ⟨h.1,by simp [Rough]⟩
    simp only [if_pos h,if_pos h0,le_refl]
  · rw [if_neg h]
    split_ifs
    · exact div_nonneg (le_max_left ..) (Nat.cast_nonneg _)
    · rfl

theorem seed_sound {n k : ℕ} (len : 2^k≤n) :
    TrueBounds n (prefixPrimes 14) (fun b s=>(seedNum k b s:ℚ)/S) := by
  rw [first_prefix]
  let P : Finset ℕ := {2,3,5,7,11}
  have hn : 0<n := (Nat.two_pow_pos k).trans_le len
  have vp : V P = 480/2310 := by norm_num [V,P]
  have scale : 0<(S:ℝ) := by norm_num [S]
  intro d s hd hs
  have x := dNum_bound len hs
  have m := (abs_le.mp (wheel_2310 hn hd))
  have price : ((d:ℝ)/n)^2*8316≤(errNum k s:ℝ)/S := by
    apply (le_div_iff₀ scale).mpr
    refine le_trans ?_ (coeff_up (8316*dNum k s^2) S (by decide))
    push_cast
    have b := pow_le_pow_left₀ (by positivity : 0≤(d:ℝ)/n) x 2
    calc
      _ ≤ ((dNum k s:ℝ)/S)^2*8316*S := by gcongr
      _ = _ := by field_simp
  have non : 0≤ T n d P := by
    apply mul_nonneg (by positivity)
    apply sum_nonneg; intro m _
    split_ifs
    · exact div_nonneg (le_max_left ..) (Nat.cast_nonneg _)
    · rfl
  have plain := (abs_le.mp (empty_seed hn hd)).2
  have upper0 : T n d P≤T n d ∅ := mul_le_mul_of_nonneg_left (raw_empty P) (by positivity)
  have ub := mul_le_mul_of_nonneg_left (min_le_left 1 ((d:ℝ)/(4*n))) (by positivity : 0≤(d:ℝ)/n)
  have wordbound : T n d P / (480/2310)-1≤(5*(S+dNum k s):ℕ)/ (S:ℝ) := by
    push_cast
    rw [mul_add,add_div,mul_div_cancel_right₀ _ scale.ne',mul_div_assoc]
    linarith only [upper0,plain,ub,x,div_nonneg (Nat.cast_nonneg (dNum k s)) scale.le]
  change -((((seedNum k false s:ℕ):ℚ)/(S:ℚ):ℚ):ℝ)≤T n d P/V P-1 ∧ T n d P/V P-1≤_
  rw [vp]
  simp only [seedNum,Bool.false_eq_true,if_false,if_true,Rat.cast_div,Rat.cast_natCast,Nat.cast_min,
    Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Rat.cast_min,Rat.cast_mul,Rat.cast_add,Rat.cast_ofNat]
  rw [←min_div_div_right scale.le,←min_div_div_right scale.le,div_self scale.ne']
  constructor
  · by_cases b : (1:ℝ)≤(errNum k s:ℝ)/S
    · rw [min_eq_left b]; linarith only [non]
    · rw [min_eq_right (le_of_not_ge b)]; linarith only [m.1,price]
  · exact le_min (m.2.trans price) (by simpa using wordbound)

end LegendreP2.DyadicBlockMachine
