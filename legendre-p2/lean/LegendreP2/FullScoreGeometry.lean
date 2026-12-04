module

public import LegendreP2.FullScoreAmplitude
public import Mathlib.Algebra.Order.Field.GeomSum

@[expose] public section

namespace LegendreP2.FullScore
open Finset Real
noncomputable section

/-- A subset of a geometric progression ending below a given ceiling. -/
theorem sum_growing (s : Finset ℕ) {r C U g : ℝ} (hr : 1<r) (hc : 0≤C)
    (hu : 0≤U) (hg : r≤g*(r-1)) (bounds : ∀a∈s,C*r^a≤U) :
    ∑a∈s,C*r^a≤g*U := by
  have rp : 0<r:=by linarith
  have gp : 0≤g:=le_of_not_gt (fun h=>by nlinarith only [mul_nonpos_of_nonpos_of_nonneg h.le (sub_nonneg.mpr hr.le),hg,hr])
  rcases s.eq_empty_or_nonempty with empty|hs
  · simp [empty,mul_nonneg gp hu]
  let k:=s.max' hs
  have cover : s⊆range (k+1):=fun a ha=>mem_range.mpr (Nat.lt_succ_of_le (s.le_max' a ha))
  have all:=sum_le_sum_of_subset_of_nonneg (f:=fun a=>C*r^a) cover (by intros;positivity)
  have geom:=geom_sum_mul r (k+1)
  have highest:=bounds k (s.max'_mem hs)
  calc
    _≤_:=all
    _=C*(∑a∈range (k+1),r^a):=by rw [mul_sum]
    _≤g*(C*r^k):=by
      apply le_of_mul_le_mul_right (a:=r-1) _ (sub_pos.mpr hr)
      rw [mul_assoc C,geom,pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left hg (mul_nonneg hc (pow_nonneg rp.le k)),hc]
    _≤_:=mul_le_mul_of_nonneg_left highest gp

/-- A finite selection from a decreasing geometric progression. -/
theorem sum_falling (s : Finset ℕ) {r C U g : ℝ} (hr : 1<r) (hc : 0≤C)
    (hu : 0≤U) (hg : r≤g*(r-1)) (bounds : ∀a∈s,C/r^a≤U) :
    ∑a∈s,C/r^a≤g*U := by
  have rp : 0<r:=by linarith
  have gp : 0≤g:=le_of_not_gt (fun h=>by nlinarith only [mul_nonpos_of_nonpos_of_nonneg h.le (sub_nonneg.mpr hr.le),hg,hr])
  rcases s.eq_empty_or_nonempty with empty|hs
  · simp [empty,mul_nonneg gp hu]
  let a:=s.min' hs
  let b:=s.max' hs
  have cover : s⊆Ico a (b+1):=fun i hi=>mem_Ico.mpr ⟨s.min'_le i hi,Nat.lt_succ_of_le (s.le_max' i hi)⟩
  have all:=sum_le_sum_of_subset_of_nonneg (f:=fun i=>C/r^i) cover (by intros;positivity)
  have ab : a≤b+1:=by have h:=s.min'_le b (s.max'_mem hs);omega
  have ir : 0<1-r⁻¹:=by rw [sub_pos,inv_lt_one₀ rp];exact hr
  have cap := bounds a (s.min'_mem hs)
  calc
    _≤_:=all
    _=C*(∑i∈Ico a (b+1),r⁻¹^i):=by simp [mul_sum,div_eq_mul_inv]
    _≤g*(C/r^a):=by
      apply le_of_mul_le_mul_right (a:=1-r⁻¹) _ ir
      rw [mul_assoc C,geom_sum_Ico_mul_neg r⁻¹ ab]
      have coeff : 1≤g*(1-r⁻¹):=by
        apply le_of_mul_le_mul_right (a:=r) _ rp
        field_simp
        linarith
      simp only [inv_pow]
      have h:=mul_le_mul_of_nonneg_left coeff (show 0≤C*(r^a)⁻¹ by positivity)
      rw [div_eq_mul_inv]
      nlinarith only [h,mul_nonneg hc (inv_nonneg.mpr (pow_nonneg rp.le (b+1)))]
    _≤_:=mul_le_mul_of_nonneg_left cap gp

private theorem root7 : (1.104:ℝ)≤2^(1/7:ℝ) := by
  apply le_of_pow_le_pow_left₀ (n:=7) (by decide) (by positivity)
  rw [←rpow_mul_natCast (by norm_num : 0≤(2:ℝ))]
  norm_num

private theorem root3_7 : (1.345:ℝ)≤2^(3/7:ℝ) := by
  apply le_of_pow_le_pow_left₀ (n:=7) (by decide) (by positivity)
  rw [←rpow_mul_natCast (by norm_num : 0≤(2:ℝ))]
  norm_num

private theorem root2 : (1.414:ℝ)≤sqrt 2 := by
  nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2),sqrt_nonneg 2]

/-- The high-frequency scale summed over an arbitrary actual subset of
dyadic boxes, using the total exponent d and row exponent a. -/
theorem high_sum (ds : Finset ℕ) (rows : ℕ→Finset ℕ) {X : ℝ} (xp : 0<X)
    (total : ∀d∈ds,(2:ℝ)^d≤X^(11/20:ℝ))
    (row : ∀d∈ds,∀a∈rows d,(2:ℝ)^a*(2:ℝ)^d≤X^(4*(2*(11/20-14/29))/3+11/20:ℝ)) :
    ∑d∈ds,∑a∈rows d,(X*((2:ℝ)^d)^4*2^a)^(1/7:ℝ)≤42*X^(14/29:ℝ) := by
  let w : ℝ:=4*(2*(11/20-14/29))/3+11/20
  let C:=X^((1+w)/7)
  have cp : 0<C:=rpow_pos_of_pos xp _
  have factor (k i : ℕ) : ((2:ℝ)^k)^(i/7:ℝ)=(2^(i/7:ℝ))^k:=by
    rw [←rpow_natCast_mul (by norm_num),←rpow_mul_natCast (by norm_num),mul_comm]
  have inside (d : ℕ) (hd : d∈ds) :
      ∑a∈rows d,(X*((2:ℝ)^d)^4*2^a)^(1/7:ℝ)≤10.62*(C*(2^(3/7:ℝ))^d) := by
    let D:ℝ:=2^d
    let c:=(X*D^4)^(1/7:ℝ)
    have dp : 0<D:=by dsimp [D];positivity
    have p : 0<c:=rpow_pos_of_pos (mul_pos xp (pow_pos dp 4)) _
    have atom a : (X*D^4*2^a)^(1/7:ℝ)=c*(2^(1/7:ℝ))^a:=by
      rw [mul_rpow (by positivity) (by positivity)]
      congr 1
      simpa only [Nat.cast_one] using factor a 1
    change (∑a∈rows d,(X*D^4*2^a)^(1/7:ℝ))≤_
    simp_rw [atom]
    apply sum_growing _ (by linarith only [root7]) p.le (by positivity) (by linarith only [root7])
    intro a ha
    rw [←atom]
    have mul : X*D^4*2^a≤X^(1+w)*D^3:=by
      rw [rpow_add xp,rpow_one]
      have h:=mul_le_mul_of_nonneg_left (row d hd a ha) (show 0≤X*D^3 by positivity)
      change X*D^3*(2^a*D)≤X*D^3*X^w at h
      linarith only [h]
    refine (rpow_le_rpow (by positivity) mul (by norm_num : (0:ℝ)≤1/7)).trans_eq ?_
    rw [mul_rpow (by positivity) (by positivity),←rpow_mul xp.le,←rpow_natCast_mul dp.le]
    change _ = X^((1+w)/7)*(2^(3/7:ℝ))^d
    congr 1
    · congr 1;ring
    · convert factor d 3 using 2 <;> norm_num
  have outside : ∑d∈ds,C*(2^(3/7:ℝ))^d≤3.90*X^(14/29:ℝ):=by
    apply sum_growing _ (by linarith only [root3_7]) cp.le (by positivity) (by linarith only [root3_7])
    intro d hd
    rw [←show ((2:ℝ)^d)^(3/7:ℝ)=(2^(3/7:ℝ))^d by exact_mod_cast factor d 3]
    have h:=mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) (total d hd) (by norm_num : (0:ℝ)≤3/7)) cp.le
    apply h.trans_eq
    dsimp [C,w];rw [←rpow_mul xp.le,←rpow_add xp];norm_num
  calc
    _≤∑d∈ds,10.62*(C*(2^(3/7:ℝ))^d):=sum_le_sum inside
    _=10.62*∑d∈ds,C*(2^(3/7:ℝ))^d:=by rw [mul_sum]
    _≤10.62*(3.90*X^(14/29:ℝ)):=mul_le_mul_of_nonneg_left outside (by norm_num)
    _≤_:=by nlinarith only [(rpow_pos_of_pos xp (14/29:ℝ))]

end
end LegendreP2.FullScore
