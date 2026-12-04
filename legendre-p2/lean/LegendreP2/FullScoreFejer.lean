module

public import LegendreP2.FloorFourier

@[expose] public section

namespace LegendreP2.FullScore
open Real Bilinear Finset Salt.LS Salt.Weil
open scoped ComplexConjugate
noncomputable section

private theorem phase_round (j : ℕ) (x : ℝ) :
    phase ((j:ℝ)*x)=phase ((j:ℝ)*(x-round x)) := by
  have h:=Salt.ExpSum.eK_add_intCast ((j:ℝ)*(x-round x)) ((j:ℤ)*round x)
  change phase _=phase _ at h
  convert h using 2
  push_cast;ring

/-- Centering the m phases yields a quarter-circle estimate, also at an integer. -/
theorem kernel_quarter {m : ℕ} (hm : 0<m) (x : ℝ) (near : (m:ℝ)*dist₁ x 0≤1/4) :
    0.49*(m:ℝ)≤kernel m x := by
  let d:=x-round x
  let pivot:=(m:ℝ)*d/2
  have dc : |d|=dist₁ x 0:=by simp [d,dist₁]
  have rot (j : ℕ) : phase ((j:ℝ)*x)*conj (phase pivot)=phase (((j:ℝ)-m/2)*d) := by
    rw [phase_round,phase_difference];unfold pivot d;congr 1;push_cast;ring
  have cosSmall : (0.7:ℝ)≤cos (π/4) := by
    rw [cos_pi_div_four]
    have ss:=sq_sqrt (x:=(2:ℝ)) (by norm_num)
    nlinarith only [ss,sqrt_nonneg 2]
  have term j (hj : j∈range m) : (0.7:ℝ)≤(phase ((j:ℝ)*x)*conj (phase pivot)).re := by
    rw [rot,phase,Complex.exp_ofReal_mul_I_re,←Real.cos_abs]
    apply cosSmall.trans (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [pi_pos]) _)
    have jc : (j:ℝ)≤m:=Nat.cast_le.mpr (mem_range.mp hj).le
    have pos : 0≤(j:ℝ):=Nat.cast_nonneg _
    have smaller : |(j:ℝ)-m/2|≤m/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    simp only [abs_mul,abs_of_nonneg pi_pos.le,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),dc]
    have h:=mul_le_mul_of_nonneg_right smaller (dist₁_nonneg x 0)
    nlinarith only [mul_le_mul_of_nonneg_left h pi_pos.le,mul_le_mul_of_nonneg_left near pi_pos.le]
  have sumreal:=sum_le_sum term
  rw [←Complex.re_sum,←Finset.sum_mul] at sumreal
  simp only [sum_const,card_range,nsmul_eq_mul] at sumreal
  have lower:=sumreal.trans (Complex.re_le_norm _)
  rw [norm_mul,Complex.norm_conj,phase_norm,mul_one] at lower
  unfold kernel
  apply (le_div_iff₀ (Nat.cast_pos.mpr hm)).mpr
  nlinarith only [pow_le_pow_left₀ (show 0≤(m:ℝ)*0.7 by positivity) lower 2]

private theorem outside {N : ℕ} {x : ℝ} (d : 0<dist₁ x 0) :
    ((N:ℝ)*‖sawtoothRem N x‖)*(π*dist₁ x 0)≤1 := by
  have b:=norm_sawtoothRem_le_dist N d.ne'
  rw [inv_eq_one_div,le_div_iff₀ (by positivity)] at b
  nlinarith only [b,mul_nonneg (norm_nonneg (sawtoothRem N x)) (mul_nonneg pi_pos.le d.le)]

theorem uniform_rem (N : ℕ) (x : ℝ) : ‖sawtoothRem N x‖≤1.25 := by
  by_cases c : (N:ℝ)*dist₁ x 0≤3/8
  · linarith only [norm_sawtoothRem_le_linear N x,c]
  · have nd : 0<(N:ℝ)*dist₁ x 0:=by linarith
    have d : 0<dist₁ x 0:=pos_of_mul_pos_right nd (Nat.cast_nonneg N)
    have h:=outside (N:=N) d
    have t : 1≤π*((N:ℝ)*dist₁ x 0) := le_trans (by norm_num : (1:ℝ)≤3*(3/8))
      (mul_le_mul pi_gt_three.le (by linarith) (by norm_num) pi_pos.le)
    nlinarith only [h,mul_le_mul_of_nonneg_right t (norm_nonneg (sawtoothRem N x))]

/-- A positive dyadic trigonometric polynomial for the actual Fourier
remainder. Its coefficient is 5.3 for every truncation N. -/
theorem kernel_sum {N J : ℕ} (hN : (N:ℝ)≤2*(2:ℝ)^J) (x : ℝ) :
    (N:ℝ)*‖sawtoothRem N x‖≤5.3*(∑j∈range (J+1),kernel (2^j) x) := by
  let d:=dist₁ x 0
  have d0 : 0≤d:=dist₁_nonneg x 0
  let P:=fun k : ℕ=>(2:ℝ)^k*d≤1/4
  have each (i : ℕ) (ij : i≤J) : kernel (2^i) x≤∑j∈range (J+1),kernel (2^j) x:=
    single_le_sum (fun k _=>kernel_nonneg (2^k) x) (mem_range.mpr (by omega))
  have remote (w : ℝ) (ww : 1<8*w*d) :
      (N:ℝ)*‖sawtoothRem N x‖≤5.3*(0.49*w) := by
    have dp : 0<d:=by by_contra! q;have dz : d=0:=le_antisymm q d0;rw [dz] at ww;linarith
    have h:=outside (N:=N) (x:=x) dp
    apply le_of_mul_le_mul_right (a:=π*d) _ (mul_pos pi_pos dp)
    have p0 : (3.1:ℝ)≤π:=by linarith only [Real.pi_gt_d2]
    have wd : 0≤w*d:=by linarith
    dsimp only [d] at h ⊢
    nlinarith only [h,ww,mul_le_mul_of_nonneg_right p0 wd]
  by_cases first : P 0
  · let j:=Nat.findGreatest P J
    have jJ : j≤J:=Nat.findGreatest_le ..
    have start : P j:=Nat.findGreatest_spec (Nat.zero_le J) first
    have k:=kernel_quarter (m:=2^j) (by positivity) x (by simpa [P,d] using start)
    push_cast at k
    have pay:=mul_le_mul_of_nonneg_left (k.trans (each j jJ)) (by norm_num : (0:ℝ)≤5.3)
    apply le_trans _ pay
    by_cases top : j=J
    · rw [top]
      have h:=mul_le_mul (uniform_rem N x) hN (Nat.cast_nonneg _) (by norm_num)
      nlinarith only [h,pow_nonneg (by norm_num : (0:ℝ)≤2) J]
    · have no : ¬P (j+1):=fun y=>Nat.not_succ_le_self j (Nat.le_findGreatest (by omega : j+1≤J) y)
      have big : 1<8*(2:ℝ)^j*d:=by dsimp [P] at no;rw [pow_succ] at no;linarith
      exact remote _ big
  · have big : 1<8*(1:ℝ)*d:=by dsimp [P] at first;norm_num at first;linarith
    have one:=each 0 (Nat.zero_le _)
    rw [pow_zero,show kernel 1 x=1 by simp [kernel,phase]] at one
    exact (remote 1 big).trans (by nlinarith only [one])

end
end LegendreP2.FullScore
