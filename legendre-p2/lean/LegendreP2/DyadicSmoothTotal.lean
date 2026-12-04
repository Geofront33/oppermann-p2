module

public import LegendreP2.DyadicSmoothPrimeMass

@[expose] public section

namespace LegendreP2.DyadicSmooth
open Finset Real
noncomputable section

private theorem log_divisors {n : ℕ} (hn : 0<n) :
    (∑ p∈n.primeFactors,log p)≤log n := by
  have pos : 0<(∏ p∈n.primeFactors,(p:ℝ)) := prod_pos (fun p hp => Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos)
  rw [←Real.log_prod (fun p hp => (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos).ne')]
  apply Real.log_le_log pos
  rw [←Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _)

private theorem count_by_divisors (n : ℕ) :
    (∑ p∈Nat.primesLE n, ((n/p:ℕ):ℝ)*log p) ≤ ∑ j∈range n,log (j+1:ℕ) := by
  calc _ = ∑ p∈Nat.primesLE n,∑ j∈range n,if p∣j+1 then log p else 0 := by
         apply sum_congr rfl
         intro p _
         rw [←sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.card_multiples]
       _ = ∑ j∈range n,∑ p∈Nat.primesLE n,if p∣j+1 then log p else 0 := sum_comm
       _ ≤ _ := by
         apply sum_le_sum
         intro j hj
         rw [←sum_filter]
         have eqn : ((Nat.primesLE n).filter fun p => p∣j+1)=(j+1).primeFactors := by
           ext p
           simp only [mem_filter,Nat.mem_primesLE,Nat.mem_primeFactors,Nat.succ_ne_zero,and_true]
           constructor
           · rintro ⟨⟨_,hp⟩,hd⟩
             exact ⟨hp,hd,by omega⟩
           · rintro ⟨hp,hd,_⟩
             exact ⟨⟨(Nat.le_of_dvd (by omega) hd).trans (mem_range.mp hj),hp⟩,hd⟩
         rw [eqn]
         exact log_divisors (by omega)

/-- Elementary log-factorial integral bound, expressed directly as a sum. -/
private theorem log_sum_le {n : ℕ} (hn : 1≤n) :
    (∑ j∈range n,log (j+1:ℕ)) ≤ ((n:ℝ)+1)*log n-n+1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have pn : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
    have nn : 0<(n:ℝ)+1 := by positivity
    have d := Real.one_sub_inv_le_log_of_pos (div_pos nn pn)
    rw [Real.log_div nn.ne' pn.ne',inv_div] at d
    have m := mul_le_mul_of_nonneg_left d nn.le
    have norm : ((n:ℝ)+1)*(1-n/(n+1))=1 := by field_simp <;> ring
    rw [norm] at m
    rw [sum_range_succ]
    push_cast at ih ⊢
    linarith only [ih,m]

theorem prime_mass_nat (theta : DyadicPrimeMass.Theta4) {n : ℕ} (big : 2≤n) :
    primeMass n ≤ log n+151.3/log n^4+(1+log n)/n := by
  have pn : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have lpos : 0<log n := Real.log_pos (by exact_mod_cast (by omega : 1<n))
  have bound (p : ℕ) (hp : p∈Nat.primesLE n) :
      (n:ℝ)*(log p/p)≤(((n/p:ℕ):ℝ)+1)*log p := by
    have pr := (Nat.mem_primesLE.mp hp).2
    have pp : 0<(p:ℝ) := by exact_mod_cast pr.pos
    have lt := (Nat.div_lt_iff_lt_mul pr.pos).mp (Nat.lt_succ_self (n/p))
    have less : (n:ℝ)≤(((n/p:ℕ):ℝ)+1)*p := by exact_mod_cast lt.le
    have ln := Real.log_nonneg (by exact_mod_cast pr.one_lt.le : 1≤(p:ℝ))
    rw [←mul_div_assoc,div_le_iff₀ pp]
    nlinarith only [mul_le_mul_of_nonneg_right less ln]
  have h : (n:ℝ)*primeMass n ≤ (∑ p∈Nat.primesLE n,((n/p:ℕ):ℝ)*log p)+Chebyshev.theta n := by
    rw [primeMass,Nat.floor_natCast,mul_sum,Chebyshev.theta_eq_sum_primesLE_log,←sum_add_distrib]
    exact sum_le_sum (fun p hp => by simpa only [add_mul,one_mul] using bound p hp)
  have t := (abs_le.mp (theta n (by exact_mod_cast big))).2
  have f := (count_by_divisors n).trans (log_sum_le (by omega))
  apply (mul_le_mul_iff_right₀ pn).mp
  have eqn : (n:ℝ)*(log n+151.3/log n^4+(1+log n)/n)=
      n*log n+151.3*n/log n^4+(1+log n) := by field_simp <;> ring
  rw [eqn]
  linarith only [h,t,f]

/-- The first mesh cell uses the full log-prime mass, including all the
small primes. The floor of the real endpoint is handled uniformly in τ. -/
theorem scaled_total (theta : DyadicPrimeMass.Theta4) {τ W : ℝ} (dt : 1≤τ) (width : 5≤W) :
    primeMass (exp (τ*W))/τ ≤ W+151.3/(W-1)^4+(W+1)*exp (-(W-1)) := by
  let X := exp (τ*W)
  let n := ⌊X⌋₊
  have pd : 0<τ := by linarith
  have pw : 0<W := by linarith
  have le : W≤τ*W := le_mul_of_one_le_left pw.le dt
  have px : 0<X := exp_pos _
  have lnX : log X=τ*W := log_exp _
  have nx : (n:ℝ)≤X := Nat.floor_le px.le
  have close : X<(n:ℝ)+1 := Nat.lt_floor_add_one _
  have hx : 5≤X := by dsimp [X]; linarith [Real.add_one_le_exp (τ*W)]
  have big : 2≤n := by exact_mod_cast (by linarith : (2:ℝ)≤n)
  have pn : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have half : exp (τ*W-1)≤n := by
    rw [exp_sub,div_le_iff₀ (exp_pos 1)]
    have two : (2:ℝ)≤exp 1 := by linarith [Real.add_one_le_exp 1]
    change X≤_
    linarith only [mul_le_mul_of_nonneg_left two pn.le,close,hx]
  have low := (Real.le_log_iff_exp_le pn).mpr half
  have wp : 0<W-1 := by linarith
  have floorlog : W-1≤log n := by linarith only [low,le]
  have logtop := (Real.log_le_log pn nx).trans_eq lnX
  have inv : ((n:ℝ))⁻¹≤exp (-(W-1)) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (exp_pos _) ((Real.le_log_iff_exp_le pn).mp floorlog)
  have a : 151.3/log n^4≤151.3/(W-1)^4 := by gcongr
  have b : 1+log n≤τ*(W+1) := by linarith only [logtop,dt]
  have c : (1+log n)/n≤τ*(W+1)*exp (-(W-1)) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul b inv (inv_nonneg.mpr pn.le) (by positivity)
  have A := prime_mass_nat theta big
  have same : primeMass (n:ℝ)=primeMass X := by simp [primeMass,n]
  rw [same] at A
  change primeMass X/τ≤_
  apply (div_le_iff₀ pd).mpr
  have spare := le_mul_of_one_le_right (by positivity : 0≤151.3/(W-1)^4) dt
  linarith only [A,logtop,a,c,spare]

end
end LegendreP2.DyadicSmooth
