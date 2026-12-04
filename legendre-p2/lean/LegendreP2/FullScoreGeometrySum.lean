module

public import LegendreP2.FullScoreGeometry

@[expose] public section

namespace LegendreP2.FullScore
open Finset Real
noncomputable section

/-- Total of the long-side term over boxes whose row has crossed the lower
cutoff. The second geometric progression uses area exponents. -/
theorem crossed_sum (ds : Finset ℕ) (rows : ℕ→Finset ℕ) {X : ℝ} (xp : 0<X)
    (total : ∀d∈ds,(2:ℝ)^d≤X^(11/20:ℝ))
    (crossed : ∀d∈ds,∀a∈rows d,X^(2*(11/20-14/29):ℝ)/2≤(2:ℝ)^a) :
    ∑d∈ds,∑a∈rows d,(2:ℝ)^d/((sqrt 2)^a) ≤ 10*X^(14/29:ℝ) := by
  let α : ℝ:=2*(11/20-14/29)
  let C:=sqrt 2 / X^(α/2)
  have cp : 0<C:=div_pos (sqrt_pos.mpr (by norm_num)) (rpow_pos_of_pos xp _)
  have rt : 1.414≤sqrt 2:=by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2),sqrt_nonneg 2]
  have rtu : sqrt 2≤1.42:=by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2),sqrt_nonneg 2]
  have inside d (hd : d∈ds) : (∑a∈rows d,(2:ℝ)^d/((sqrt 2)^a))≤3.42*(C*2^d):=by
    apply sum_falling _ (by linarith only [rt]) (by positivity) (by positivity) (by linarith only [rt])
    intro a ha
    have lo:=sqrt_le_sqrt (crossed d hd a ha)
    change sqrt (X^α/2)≤sqrt ((2:ℝ)^a) at lo
    rw [sqrt_div (rpow_pos_of_pos xp _).le,sqrt_eq_rpow (X^α),←rpow_mul xp.le,show α*(1/2)=α/2 by ring] at lo
    have qa : sqrt ((2:ℝ)^a)=(sqrt 2)^a:= by rw [sqrt_eq_rpow,sqrt_eq_rpow,←rpow_natCast_mul (by norm_num),←rpow_mul_natCast (by norm_num),mul_comm]
    rw [qa] at lo
    have denom : X^(α/2)≤(sqrt 2)^a*sqrt 2:=(div_le_iff₀ (by positivity)).mp lo
    dsimp [C]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (rpow_pos_of_pos xp _)]
    nlinarith only [mul_le_mul_of_nonneg_left denom (show 0≤(2:ℝ)^d by positivity)]
  have outside : ∑d∈ds,C*2^d≤2*(C*X^(11/20:ℝ)):=
    sum_growing _ (by norm_num) cp.le (by positivity) (by norm_num) (fun d hd=>mul_le_mul_of_nonneg_left (total d hd) cp.le)
  calc
    _ ≤ ∑d∈ds,3.42*(C*2^d):=sum_le_sum inside
    _ = 3.42*∑d∈ds,C*2^d:=by rw [mul_sum]
    _ ≤ 3.42*(2*(C*X^(11/20:ℝ))):=mul_le_mul_of_nonneg_left outside (by norm_num)
    _ = 6.84*sqrt 2*X^(14/29:ℝ):=by
      dsimp [C]
      rw [div_mul_eq_mul_div, mul_div_assoc,←rpow_sub xp]
      change _*(2*(sqrt 2*X^((11/20:ℝ)-α/2)))=_
      rw [show (11/20:ℝ)-α/2=14/29 by dsimp [α];norm_num]
      ring
    _ ≤ _:=by nlinarith only [mul_le_mul_of_nonneg_right rtu (rpow_pos_of_pos xp (14/29:ℝ)).le,(rpow_pos_of_pos xp (14/29:ℝ))]

/-- The corresponding sum before the row crosses the cutoff. Fixing the
column makes the terms a geometric progression with ratio sqrt 2. -/
theorem short_sum (cols : Finset ℕ) (rows : ℕ→Finset ℕ) {X L : ℝ} (xp : 0<X)
    (num : (cols.card:ℝ)≤0.70*L)
    (balanced : ∀b∈cols,∀a∈rows b,(2:ℝ)^b*(sqrt 2)^a≤X^(14/29:ℝ)) :
    ∑b∈cols,∑a∈rows b,(2:ℝ)^b*(sqrt 2)^a≤2.4*L*X^(14/29:ℝ):=by
  have rt : 1.414≤sqrt 2:=by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤2),sqrt_nonneg 2]
  have b:=rpow_pos_of_pos xp (14/29:ℝ)
  have n0 : (0:ℝ)≤L:=by linarith only [num,(Nat.cast_nonneg cols.card : (0:ℝ)≤(cols.card:ℝ))]
  calc
    _≤∑_i∈cols,3.42*X^(14/29:ℝ):=sum_le_sum (fun i hi=>sum_growing _ (r:=sqrt 2) (C:=(2:ℝ)^i) (by linarith only [rt]) (by positivity) b.le (by linarith only [rt]) (balanced i hi))
    _≤_:=by
      simp only [sum_const,nsmul_eq_mul]
      nlinarith only [mul_le_mul_of_nonneg_right num b.le,mul_nonneg n0 b.le]

/-- The two residual powers can each absorb all possible boxes, already at
the left endpoint of the height range. -/
theorem residual_power {X : ℝ} (xp : 0<X) (hl : 2500≤log X) {s : ℝ}
    (hs : s≤0.463) :
    (log X)^2*X^s ≤ X^(14/29:ℝ) := by
  let L:=log X
  have lp : 0<L:=by dsimp [L];linarith
  have tay:=Real.pow_div_factorial_le_exp (0.019*L) (by positivity) 6
  norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.reduceMul,Nat.cast_ofNat] at tay
  rw [show (19/1000:ℝ)=0.019 by norm_num] at tay
  have power:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2500) hl 4
  have gain : 720≤(0.019:ℝ)^6*L^4 := by dsimp [L];linarith only [power]
  have norm : L^2≤exp (0.019*L):=by
    apply le_trans ?_ tay
    apply (le_div_iff₀ (by norm_num)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right gain (sq_nonneg L)]
  change L^2*X^s≤_
  rw [rpow_def_of_pos xp,rpow_def_of_pos xp]
  calc
    _≤exp (0.019*L)*exp (L*s):=mul_le_mul_of_nonneg_right norm (exp_pos _).le
    _≤_:=by rw [←exp_add,exp_le_exp];change _≤L*(14/29);nlinarith only [mul_le_mul_of_nonneg_left hs lp.le,lp]

end
end LegendreP2.FullScore
