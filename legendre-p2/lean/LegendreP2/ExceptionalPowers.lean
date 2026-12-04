module

public import LegendreP2.ExceptionalMean
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

namespace LegendreP2.ExceptionalMean
open Finset Real Chebyshev
noncomputable section

/-- The actual primes of the interval (x,y], with the endpoint convention of ψ. -/
def intervalPrimes (x y : ℝ) := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊

theorem mem_intervalPrimes {x y : ℝ} (hx : 0≤x) (hy : 0≤y) (p : ℕ) :
    p∈intervalPrimes x y ↔ p.Prime ∧ x<p ∧ (p:ℝ)≤y := by
  simp only [intervalPrimes,mem_sdiff,Nat.mem_primesLE,Nat.le_floor_iff hx,Nat.le_floor_iff hy]
  constructor
  · rintro ⟨⟨h,pr⟩,no⟩; exact ⟨pr,lt_of_not_ge (fun hh => no ⟨hh,pr⟩),h⟩
  · rintro ⟨pr,l,h⟩; exact ⟨⟨h,pr⟩,fun b => l.not_ge b.1⟩

theorem theta_difference {x y : ℝ} (hxy : x≤y) :
    theta y-theta x = ∑ p∈intervalPrimes x y,log p := by
  rw [theta_eq_sum_primesLE,theta_eq_sum_primesLE,intervalPrimes]
  exact (sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono hxy))).symm

/-- Four possible integer bases at any fixed higher exponent suffice for
the complete enlarged shoulder interval. -/
theorem four_bases_card {m j : ℕ} (hj : 2≤j) (s : Finset ℕ)
    (hs : ∀ p∈s, 1≤p ∧ m^2≤p^j ∧ p^j≤(m+3)^2) : s.card≤4 := by
  rcases s.eq_empty_or_nonempty with rfl | ne
  · simp
  let a := s.min' ne
  have ha := hs a (s.min'_mem ne)
  have sub : s⊆Ico a (a+4) := by
    intro p hp
    exact mem_Ico.mpr ⟨s.min'_le _ hp,at_most_four_bases hj ha.1 ha.2.1 (hs p hp).2.2⟩
  exact (card_le_card sub).trans (by rw [Nat.card_Ico]; omega)

private theorem one_exponent {m j : ℕ} (hj : 2≤j) {x y : ℝ}
    (lo : (m:ℝ)^2≤x) (hxy : x≤y) (hi : y≤((m:ℝ)+3)^2) :
    theta (y^(1/(j:ℝ)))-theta (x^(1/(j:ℝ))) ≤ 4*(2*log ((m:ℝ)+3)) := by
  let S := intervalPrimes (x^(1/(j:ℝ))) (y^(1/(j:ℝ)))
  have hx : 0≤x := (sq_nonneg _).trans lo
  have hy := hx.trans hxy
  have jp : (0:ℝ)<j := by exact_mod_cast (by omega : 0<j)
  have bounds (p : ℕ) (hp : p∈S) : 1≤p ∧ m^2≤p^j ∧ p^j≤(m+3)^2 := by
    obtain ⟨pr,h₁,h₂⟩ := (mem_intervalPrimes (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _) p).mp hp
    rw [one_div,Real.rpow_inv_lt_iff_of_pos hx (Nat.cast_nonneg _) jp,Real.rpow_natCast] at h₁
    rw [one_div,Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) hy jp,Real.rpow_natCast] at h₂
    exact ⟨pr.one_le,by exact_mod_cast lo.trans h₁.le,by exact_mod_cast h₂.trans hi⟩
  have log_pos : 0≤log ((m:ℝ)+3) := Real.log_nonneg (by linarith [show (0:ℝ)≤m by positivity])
  rw [theta_difference (Real.rpow_le_rpow hx hxy (by positivity))]
  have mx := S.sum_le_card_nsmul (fun p => log (p:ℝ)) (2*log ((m:ℝ)+3)) (by
    intro p hp
    have b := bounds p hp
    have pbound := (Nat.le_self_pow (by omega : j≠0) p).trans b.2.2
    have r : (p:ℝ)≤((m:ℝ)+3)^2 := by exact_mod_cast pbound
    rw [←show log (((m:ℝ)+3)^2)=2*log ((m:ℝ)+3) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by exact_mod_cast (by omega : 0<p)) r)
  rw [nsmul_eq_mul] at mx
  exact mx.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast four_bases_card hj S bounds) (by positivity))

/-- Contribution of all higher prime powers between arbitrary real endpoints
of the enlarged square interval. The theta difference retains the ordinary primes. -/
theorem psi_power_error {m : ℕ} (hm : 2≤m) {x y : ℝ}
    (lo : (m:ℝ)^2≤x) (hxy : x≤y) (hi : y≤((m:ℝ)+3)^2) :
    psi y-psi x ≤ theta y-theta x + 16*log ((m:ℝ)+3)^2/log 2 := by
  let N := ⌊2*log ((m:ℝ)+3)/log 2⌋₊
  have mp : (2:ℝ)≤m := by exact_mod_cast hm
  have x₂ : 2≤x := le_trans (by nlinarith : (2:ℝ)≤(m:ℝ)^2) lo
  have l2 : 0<log 2 := Real.log_pos (by norm_num)
  have lm : 0≤log ((m:ℝ)+3) := Real.log_nonneg (by linarith)
  have lim (t : ℝ) (h : x≤t) (h' : t≤y) : ⌊log t/log 2⌋₊≤N := by
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ l2.le
    have a := Real.log_le_log (by linarith : 0<t) (h'.trans hi)
    simpa [Real.log_pow] using a
  rw [psi_eq_theta_add_sum_theta' (x₂.trans hxy) (lim y hxy le_rfl),
    psi_eq_theta_add_sum_theta' x₂ (lim x le_rfl hxy)]
  have cap : (N:ℝ)≤2*log ((m:ℝ)+3)/log 2 := Nat.floor_le (by positivity)
  have maj := (Icc 2 N).sum_le_card_nsmul (fun j : ℕ => theta (y^(1/(j:ℝ)))-theta (x^(1/(j:ℝ))))
    (4*(2*log ((m:ℝ)+3))) (fun j hj => one_exponent (mem_Icc.mp hj).1 lo hxy hi)
  rw [nsmul_eq_mul,Finset.sum_sub_distrib] at maj
  have card : ((Icc 2 N).card:ℝ)≤N := by exact_mod_cast (by rw [Nat.card_Icc]; omega : (Icc 2 N).card≤N)
  have bound := maj.trans (mul_le_mul_of_nonneg_right (card.trans cap) (by positivity))
  have eqn : (2*log ((m:ℝ)+3)/log 2)*(4*(2*log ((m:ℝ)+3)))=16*log ((m:ℝ)+3)^2/log 2 := by ring
  rw [eqn] at bound
  linarith only [bound]

/-- Actual exterior prime contributions, including both closed square endpoints. -/
def outsidePrimes (n : ℕ) (x y : ℝ) :=
  (intervalPrimes x y).filter (fun p => p≤n^2 ∨ (n+1)^2≤p)

/-- One inequality for the central segment and both shoulder segments. -/
theorem psi_exception_interval {n : ℕ} (hn : 3≤n) (missing : ¬InSquare n) {x y : ℝ}
    (lo : ((n:ℝ)-1)^2≤x) (hxy : x≤y) (hi : y≤((n:ℝ)+2)^2) :
    psi y-psi x ≤ (∑ p∈outsidePrimes n x y,log p) + 16*log ((n:ℝ)+2)^2/log 2 := by
  have id : outsidePrimes n x y=intervalPrimes x y := by
    apply Finset.filter_true_of_mem
    intro p hp
    have h := (mem_intervalPrimes ((sq_nonneg _).trans lo) (((sq_nonneg _).trans lo).trans hxy) p).mp hp
    by_contra! bad
    exact missing ⟨p,bad.1,bad.2,Or.inl h.1⟩
  have cm : ((n-1:ℕ):ℝ)=(n:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤n)]; norm_num
  have upper : ((n-1:ℕ):ℝ)+3=(n:ℝ)+2 := by rw [cm]; ring
  have bound := psi_power_error (m:=n-1) (by omega) (by simpa only [cm] using lo) hxy
    (by simpa only [upper] using hi)
  rw [upper,theta_difference hxy,←id] at bound
  exact bound

/-- A segment lying inside a square interval has only the higher prime powers
when that square interval is exceptional, even at its right square endpoint. -/
theorem psi_exception_central {n : ℕ} (hn : 3≤n) (missing : ¬InSquare n) {x y : ℝ}
    (lo : (n:ℝ)^2≤x) (hxy : x≤y) (hi : y≤((n:ℝ)+1)^2) :
    psi y-psi x ≤ 16*log ((n:ℝ)+2)^2/log 2 := by
  have np : (0:ℝ)≤n := Nat.cast_nonneg _
  have bound := psi_exception_interval hn missing
    (by nlinarith [show (3:ℝ)≤n by exact_mod_cast hn] : ((n:ℝ)-1)^2≤x) hxy
    (by nlinarith : y≤((n:ℝ)+2)^2)
  have empty : outsidePrimes n x y=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨h,side⟩ := Finset.mem_filter.mp hp
    obtain ⟨pr,h₁,h₂⟩ := (mem_intervalPrimes ((sq_nonneg _).trans lo) (((sq_nonneg _).trans lo).trans hxy) p).mp h
    rcases side with l | r
    · exact (lo.trans_lt h₁).not_ge (by exact_mod_cast l)
    · have eqn : p=(n+1)^2 := le_antisymm (by exact_mod_cast h₂.trans hi) r
      exact Nat.Prime.not_prime_pow (by decide : 2≤2) (eqn ▸ pr)
  simpa only [empty,Finset.sum_empty,zero_add] using bound

/-- The quantitative loss used for the defect on both shoulders. The
height bound is κan with a=1/4, and δ≤κ/n follows from n≤U. -/
theorem shoulder_power_budget {n h δ : ℝ} (hn : 2^218≤n) (hlo : 0.36*n≤h)
    (hd : δ≤1.44/n) : δ + 16*log (n+2)^2/(h*log 2) < 0.00000001 := by
  have huge : (2*10^24:ℝ)≤n := (by norm_num : (2*10^24:ℝ)≤2^218).trans hn
  have np : 0<n := by linarith only [huge]
  have hp : 0<h := by linarith only [np,hlo]
  have pos : 0<n+2 := by linarith only [np]
  have lpos := Real.log_nonneg (by linarith only [np] : 1≤n+2)
  have rt := Real.sqrt_pos.mpr pos
  have expr := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr rt)
  rw [Real.log_sqrt rt.le,Real.log_sqrt pos.le] at expr
  have logroot := pow_le_pow_left₀ lpos (by linarith only [expr] : log (n+2)≤4*√(√(n+2))) 2
  have sq : log (n+2)^2≤16*√(n+2) := by
    nlinarith only [logroot,Real.sq_sqrt rt.le]
  have root : √(n+2)≤n/10^12 := Real.sqrt_le_iff.mpr ⟨by positivity,by
    nlinarith only [mul_nonneg (sub_nonneg.mpr huge) np.le,huge]⟩
  have l2 : (0.5:ℝ)<log 2 := by
    have p := (MainTerm.log_bounds 2 (1/2) 1 3 (by norm_num) (by decide +kernel) (by decide +kernel)).1
    norm_num at p; linarith only [p]
  have denom := mul_le_mul hlo l2.le (by norm_num : (0:ℝ)≤0.5) hp.le
  have s : 16*log (n+2)^2/(h*log 2)<0.000000002 := by
    apply (div_lt_iff₀ (mul_pos hp (by linarith only [l2]))).mpr
    linarith only [sq,root,denom,np]
  have d : 1.44/n<0.000000001 := (div_lt_iff₀ np).mpr (by linarith only [huge])
  linarith only [hd,s,d]

end
end LegendreP2.ExceptionalMean
