import OppermannP2.Analytic.HeadTail.ScoreSievePrefixPointwiseMomentsExperiment
import OppermannP2.Analytic.ScoreSieveDyadicBudgetWheel

/-! Fold dilution for three physical moments. Quotient dyadic boxes may
have arbitrary positive integer endpoints. -/

namespace OppermannP2.PrefixFoldPrice
open Real Finset
open ScoreSievePrefixPointwiseMomentsExperiment
open ScoreSieveFrequencyBoxExperiment
open ScoreSievePrefixFourierKernelExperiment (uniformPrice)

noncomputable section

def mono (X y M N c d a b : ℝ) : ℝ := X^c * M^a * N^b * y^(-d)

private theorem squared_div_rpow {e : ℝ} (ep : 0 < e) {x : ℝ} (x0 : 0 ≤ x) (t : ℝ) :
    (x/e^2)^t = x^t/e^(2*t) := by
  rw [div_rpow x0 (sq_nonneg _),←rpow_natCast,←rpow_mul ep.le]
  norm_num

/-- A single e-rescaling handles both nonzero determinant moments.
The factor e^{-2} is the dilution of the tent integral itself. -/
theorem folded_monomial {e X y M N M' N' c d a b : ℝ}
    (ep : 0 < e) (xp : 0 ≤ X) (yp : 0 ≤ y)
    (m : 0 ≤ M) (n : 0 ≤ N) (mp : 0 ≤ M') (np : 0 ≤ N')
    (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (mcap : M' ≤ 3*M/e) (ncap : N' ≤ 3*N/e) :
    e^(-2:ℝ)*mono (X/e^2) (y/e^2) M' N' c d a b ≤ 3^(a+b)*e^(-2-2*c-a-b+2*d)*mono X y M N c d a b := by
  have aBound := rpow_le_rpow mp mcap a0
  have bBound := rpow_le_rpow np ncap b0
  have hmul := mul_le_mul aBound bBound (rpow_nonneg np _) (rpow_nonneg (mp.trans mcap) _)
  have monotone : e^(-2:ℝ)*mono (X/e^2) (y/e^2) M' N' c d a b ≤ e^(-2:ℝ)*mono (X/e^2) (y/e^2) (3*M/e) (3*N/e) c d a b := by
    have s := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmul (show 0 ≤ e^(-2:ℝ)*(X/e^2)^c by positivity))
      (show 0 ≤ (y/e^2)^(-d) by positivity)
    unfold mono
    simpa only [mul_assoc] using s
  apply monotone.trans_eq
  unfold mono
  rw [squared_div_rpow ep xp,squared_div_rpow ep yp,
    div_rpow (by positivity : 0 ≤ 3*M) ep.le,div_rpow (by positivity : 0 ≤ 3*N) ep.le,
    mul_rpow (by norm_num : 0 ≤ (3:ℝ)) m,mul_rpow (by norm_num : 0 ≤ (3:ℝ)) n]
  simp only [div_eq_mul_inv,←rpow_neg ep.le]
  calc
    _ = (3^a*3^b)*(e^(-2:ℝ)*e^(-(2*c))*e^(-a)*e^(-b)*e^(-(2*(-d))))*
      (X^c * M^a * N^b * y^(-d)) := by ring
    _ = _ := by
      rw [←rpow_add (by norm_num : (0:ℝ) < 3)]
      repeat rw [←rpow_add ep]
      congr 2
      try ring

/-- No ceil threshold is needed for the diagonal. The gcd logarithm
does not grow on the quotient box. -/
theorem folded_diagonal {M N M' N' : ℕ} (mp' : 0 < M') (np' : 0 < N') (np : 0 < N)
    {e y : ℝ} (ep : 0 < e) (yp : 0 < y) (mcap : (M':ℝ) ≤ 3*(M:ℝ)/e) (ncap : N' ≤ N) :
    e^(-2:ℝ) *
      (diagonal M' N' ((1:ℝ)/M') * ((M':ℝ)*N'/(y/e^2))^(1/2:ℝ)) ≤ sqrt 3 * e^(-(3/2):ℝ) * (sqrt (2*(4+log (N:ℝ)/2)) * sqrt ((M:ℝ)/y)) := by
  have scaled : 0 < y/e^2 := by positivity
  have n' : (0:ℝ) < N' := by exact_mod_cast np'
  have n : (0:ℝ) < N := by exact_mod_cast np
  have p := diagonal_moment mp' np' (eta:=1) zero_le_one scaled
  rw [one_pow,one_mul] at p
  rw [p]
  have logCap : log (N':ℝ) ≤ log (N:ℝ) := log_le_log n' (by exact_mod_cast ncap)
  have gcdCap : sqrt (2*(4+log (N':ℝ)/2)) ≤ sqrt (2*(4+log (N:ℝ)/2)) :=
    sqrt_le_sqrt (by linarith only [logCap])
  have dilate : (M':ℝ)/(y/e^2) ≤ 3*e*((M:ℝ)/y) := by
    refine (div_le_div_of_nonneg_right mcap scaled.le).trans_eq ?_
    field_simp [ep.ne',yp.ne']
  have spatial := sqrt_le_sqrt dilate
  rw [sqrt_mul (by positivity : 0 ≤ 3*e),sqrt_mul (by norm_num : (0:ℝ) ≤ 3)] at spatial
  refine (mul_le_mul_of_nonneg_left (mul_le_mul gcdCap spatial (by positivity) (by positivity))
    (by positivity)).trans_eq ?_
  have gain : e^(-2:ℝ)*sqrt e = e^(-(3/2):ℝ) := by
    rw [sqrt_eq_rpow,←rpow_add ep]
    norm_num
  calc
    _ = sqrt 3*(e^(-2:ℝ)*sqrt e)*(sqrt (2*(4+log (N:ℝ)/2))*sqrt ((M:ℝ)/y)) := by ring
    _ = _ := by rw [gain]

/-- The folded short cap supplies a single two-term bound for every
divisor. This applies to either positive dyadic short rate. -/
theorem short_power_le {N e X a b : ℝ} (n0 : 0 ≤ N) (e0 : 0 ≤ e) (x0 : 0 ≤ X) (b0 : 0 ≤ b)
    (support : N ≤ max (X^(3*a/2)) (e*X^a)) :
    N^b ≤ X^(3*a*b/2) + e^b*X^(a*b) := by
  rcases le_total (X^(3*a/2)) (e*X^a) with le | ge
  · have branch := support.trans_eq (max_eq_right le)
    have power := rpow_le_rpow n0 branch b0
    rw [mul_rpow e0 (rpow_nonneg x0 _),←rpow_mul x0] at power
    exact power.trans (le_add_of_nonneg_left (rpow_nonneg x0 _))
  · have branch := support.trans_eq (max_eq_left ge)
    have power := rpow_le_rpow n0 branch b0
    rw [←rpow_mul x0,show 3*a/2*b=3*a*b/2 by ring] at power
    exact power.trans (le_add_of_nonneg_right (by positivity))


/-- The complete unweighted Fourier price, in original box scales after
one common divisor is removed. The later transport cost multiplies the
whole price. -/
theorem uniform_folded_price {M N M' N' : ℕ} (mp' : 0 < M') (np' : 0 < N') (np : 0 < N)
    {e X y : ℝ} (ep : 0 < e) (xp : 0 < X) (yp : 0 < y)
    (mcap : (M':ℝ) ≤ 3*(M:ℝ)/e) (ncap : (N':ℝ) ≤ 3*(N:ℝ)/e) (ns : N' ≤ N) :
    let X' := X/e^2
    let y' := y/e^2
    let Q' := (M':ℝ)*N'/y'
    e^(-2:ℝ)*uniformPrice M' N' X' ((1:ℝ)/M') 1 Q' ≤ 6.27*(sqrt 3 * e^(-(3/2):ℝ) *
        (sqrt (2*(4+log (N:ℝ)/2))*sqrt ((M:ℝ)/y))) +
      15.2*sqrt (16*sqrt 8)*3^(11/4:ℝ)*e^(-(9/4):ℝ)*
        mono X y M N (-1/4) 1 (5/4) (3/2) +
      24.6*sqrt (32*sqrt 2)*3^(3/2:ℝ)*e^(-(3/2):ℝ)*
        mono X y M N (1/4) (5/4) (1/2) 1 := by
  intro X' y' Q'
  have x' : 0 < X' := by dsimp [X']; positivity
  have ypi : 0 < y' := by dsimp [y']; positivity
  have d := folded_diagonal mp' np' np ep yp mcap ns
  have p := folded_monomial ep xp.le yp.le (Nat.cast_nonneg M) (Nat.cast_nonneg N)
    (Nat.cast_nonneg M') (Nat.cast_nonneg N') (a:=1/2) (b:=1) (c:=1/4) (d:=5/4)
    (by norm_num) (by norm_num) mcap ncap
  have i := folded_monomial ep xp.le yp.le (Nat.cast_nonneg M) (Nat.cast_nonneg N)
    (Nat.cast_nonneg M') (Nat.cast_nonneg N') (a:=5/4) (b:=3/2) (c:=-1/4) (d:=1)
    (by norm_num) (by norm_num) mcap ncap
  have invEq :
      sqrt (16*sqrt 8)*(M':ℝ)^(5/4:ℝ)*(N':ℝ)^(3/2:ℝ)/(y'*X'^(1/4:ℝ)) =
        sqrt (16*sqrt 8)*mono X' y' M' N' (-1/4) 1 (5/4) (3/2) := by
    unfold mono
    rw [show (-1/4:ℝ) = -(1/4:ℝ) by ring, rpow_neg x'.le, rpow_neg ypi.le, rpow_one]
    field_simp [ypi.ne',ne_of_gt (rpow_pos_of_pos x' (1/4:ℝ))]
  have posEq :
      sqrt (32*sqrt 2)*X'^(1/4:ℝ)*(M':ℝ)^(1/2:ℝ)*N'/y'^(5/4:ℝ) =
        sqrt (32*sqrt 2)*mono X' y' M' N' (1/4) (5/4) (1/2) 1 := by
    unfold mono
    rw [rpow_one,rpow_neg ypi.le]
    ring
  have invP := inverse_moment mp' np' x' zero_le_one ypi (rho:=1)
  have posP := positive_moment mp' np' x' zero_le_one ypi (rho:=1)
  simp only [one_pow,one_mul] at invP posP
  rw [invEq] at invP
  rw [posEq] at posP
  have pi := mul_le_mul_of_nonneg_left i (show 0 ≤ 15.2*sqrt (16*sqrt 8) by positivity)
  have pp := mul_le_mul_of_nonneg_left p (show 0 ≤ 24.6*sqrt (32*sqrt 2) by positivity)
  have pd := mul_le_mul_of_nonneg_left d (show (0:ℝ) ≤ 6.27 by norm_num)
  unfold uniformPrice
  rw [mul_assoc (15.2:ℝ),mul_assoc (24.6:ℝ)]
  dsimp [Q']
  rw [invP,posP]
  norm_num only [show (5/4:ℝ)+3/2=11/4 by norm_num,
    show (1/2:ℝ)+1=3/2 by norm_num,
    show (-2:ℝ)-2*(-1/4)-5/4-3/2+2*1=-(9/4) by norm_num,
    show (-2:ℝ)-2*(1/4)-1/2-1+2*(5/4)=-(3/2) by norm_num] at pi pp
  dsimp [X',y'] at *
  linarith only [pi,pp,pd]

/-- A common outer collector for nonzero folded moments. The short
footprint is a union of two simple supports, paid simultaneously in one
sum over e. -/
theorem folded_nonzero_sum (K : Finset ℕ) (T : ℕ → Finset (ℕ×ℕ))
    (A B : (ℕ×ℕ) → ℝ) {X a d b count kappa : ℝ} (x0 : 0 ≤ X) (b0 : 0 ≤ b)
    (d0 : 0 ≤ d)
    (ePos : ∀ e∈K, 0 < e)
    (size : ∀ e∈K, ((T e).card:ℝ) ≤ count)
    (degree : ∀ e∈K, ∀ k∈T e, 0 ≤ A k ∧ A k ≤ d)
    (short : ∀ e∈K, ∀ k∈T e, 0 ≤ B k ∧ B k ≤ max (X^(3*a/2)) ((e:ℝ)*X^a)) :
    (∑ e∈K,(e:ℝ)^(-kappa) * ∑ k∈T e,A k*(B k)^b) ≤ count*d*(X^(3*a*b/2)*(∑ e∈K,(e:ℝ)^(-kappa)) +
        X^(a*b)*(∑ e∈K,(e:ℝ)^(-(kappa-b)))) := by
  have outer (e : ℕ) (he : e∈K) :
      (∑ k∈T e,A k*(B k)^b) ≤ count*d*(X^(3*a*b/2)+(e:ℝ)^b*X^(a*b)) := by
    have p : 0 ≤ X^(3*a*b/2)+(e:ℝ)^b*X^(a*b) := by positivity
    calc
      _ ≤ ∑ _ ∈ T e,d*(X^(3*a*b/2)+(e:ℝ)^b*X^(a*b)) := by
        exact sum_le_sum fun k hk => mul_le_mul (degree e he k hk).2
          (short_power_le (short e he k hk).1 (Nat.cast_nonneg _) x0 b0 (short e he k hk).2)
          (rpow_nonneg (short e he k hk).1 b) d0
      _ = ((T e).card:ℝ)*(d*(X^(3*a*b/2)+(e:ℝ)^b*X^(a*b))) := by simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right (size e he) (mul_nonneg d0 p)).trans_eq (by ring)
  calc
    _ ≤ ∑ e∈K,(e:ℝ)^(-kappa)*(count*d*(X^(3*a*b/2)+(e:ℝ)^b*X^(a*b))) :=
      sum_le_sum fun e he => mul_le_mul_of_nonneg_left (outer e he) (by positivity)
    _ = _ := by
      simp only [mul_add,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro e he
      have ep : (0:ℝ) < e := by exact_mod_cast ePos e he
      have combine : (e:ℝ)^(-kappa)*(e:ℝ)^b = (e:ℝ)^(-(kappa-b)) := by
        rw [←rpow_add ep,show -kappa+b=-(kappa-b) by ring]
      rw [←combine]
      ring

#print axioms uniform_folded_price
#print axioms folded_nonzero_sum

#print axioms folded_monomial
#print axioms folded_diagonal
#print axioms short_power_le

end
end OppermannP2.PrefixFoldPrice
