module

public import LegendreP2.DyadicTentModes
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace LegendreP2.TentFourier
open Finset Bilinear MeasureTheory intervalIntegral
noncomputable section

def rectPhase (P D : Finset ℕ) (a b : ℕ→ℂ) (k : ℤ) (x : ℝ) : ℂ :=
  ∑p∈P,∑d∈D,a p*b d*phase (k*(x/(p*d:ℕ)))

def rectMode (P D : Finset ℕ) (a b : ℕ→ℂ) (n : ℕ) (c : ℝ) (k : ℤ) : ℂ :=
  ∑p∈P,∑d∈D,a p*b d*highMode n (p*d) c k

theorem modes_sum {n : ℕ} (hn : 0<n) (P D : Finset ℕ) (w c : ℕ→ℝ)
    (pp : ∀p∈P,0<p) (dd : ∀d∈D,0<d) :
    HasSum (rectMode P D (fun p=>(w p:ℂ)) (fun d=>(c d:ℂ)) n ((n:ℝ)^2+n))
      (DyadicBlockMachine.rectangle n P D w c:ℂ) := by
  unfold rectMode DyadicBlockMachine.rectangle
  push_cast
  apply hasSum_sum
  intro p hp
  apply hasSum_sum
  intro d hd
  exact (discrepancy_series hn (Nat.mul_pos (pp p hp) (dd d hd))).mul_left ((w p:ℂ)*c d)

private theorem high_separated {M L : ℝ} (hM : M≠0) (hL : L≠0)
    (P D : Finset ℕ) (a b : ℕ→ℂ) (n : ℕ) (x : ℝ) (k : ℤ) :
    let F:=rectPhase P D (fun p=>a p*(p:ℂ)/(2*M)) (fun d=>b d*(d:ℂ)/(2*L)) k
    rectMode P D a b n x k=(M*L/((Real.pi:ℂ)^2*(k:ℂ)^2*n))*(2*F x-F (x+n)-F (x-n)) := by
  dsimp only
  unfold rectMode rectPhase highMode
  simp only [mul_sum,←sum_sub_distrib,mul_sub]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro d _
  push_cast
  have m0:=Complex.ofReal_ne_zero.mpr hM
  have l0:=Complex.ofReal_ne_zero.mpr hL
  field_simp
  norm_num

theorem high_mode_bound {n : ℕ} (P D : Finset ℕ) (a b : ℕ→ℂ) {k : ℤ} {M L x U : ℝ}
    (mpos : 0<M) (lpos : 0<L)
    (estimate : ∀t∈Set.Icc (x-n) (x+n),
      ‖rectPhase P D (fun p=>a p*(p:ℂ)/(2*M)) (fun d=>b d*(d:ℂ)/(2*L)) k t‖≤U) :
    ‖rectMode P D a b n x k‖≤4*M*L/(Real.pi^2*(k:ℝ)^2*n)*U := by
  let f:=rectPhase P D (fun p=>a p*(p:ℂ)/(2*M)) (fun d=>b d*(d:ℂ)/(2*L)) k
  have mid := estimate x ⟨by linarith [Nat.cast_nonneg (α:=ℝ) n],by linarith [Nat.cast_nonneg (α:=ℝ) n]⟩
  have order : x-(n:ℝ)≤x+n := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have plus:=estimate (x+n) ⟨order,le_rfl⟩
  have minus:=estimate (x-n) ⟨le_rfl,order⟩
  change ‖f _‖≤U at mid plus minus
  have bound : ‖2*f x-f (x+n)-f (x-n)‖≤4*U := by
    have step:=norm_sub_le (2*f x) (f (x+n))
    simp only [norm_mul,Complex.norm_ofNat] at step
    linarith only [step,norm_sub_le (2*f x-f (x+n)) (f (x-n)),mid,plus,minus]
  rw [high_separated mpos.ne' lpos.ne',norm_mul]
  apply (mul_le_mul_of_nonneg_left bound (norm_nonneg _)).trans_eq
  simp only [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos mpos,abs_of_pos lpos,abs_of_pos Real.pi_pos,Complex.norm_intCast,
    Complex.norm_natCast,sq_abs]
  ring

private def avg (f : ℝ→ℝ→ℂ) := ∫ s in (0:ℝ)..1,∫t in (0:ℝ)..1,f s t

private theorem avg_sum {ι : Type*} (s : Finset ι) (f : ι→ℝ→ℝ→ℂ)
    (cont : ∀i∈s,Continuous (f i).uncurry) :
    avg (fun x y=>∑i∈s,f i x y)=∑i∈s,avg (f i) := by
  unfold avg
  have inner (x : ℝ) (i : ι) (hi : i∈s) : Continuous (f i x) :=
    (cont i hi).comp (continuous_const.prodMk continuous_id)
  simp_rw [intervalIntegral.integral_finsetSum (fun i hi=>(inner _ i hi).intervalIntegrable ..)]
  exact intervalIntegral.integral_finsetSum (fun i hi=>(continuous_parametric_intervalIntegral_of_continuous' (cont i hi) 0 1).intervalIntegrable ..)

private theorem avg_mul (v : ℂ) (f : ℝ→ℝ→ℂ) :
    avg (fun x y=>v*f x y)=v*avg f := by simp [avg,intervalIntegral.integral_const_mul]

private theorem avg_norm {U : ℝ} {f : ℝ→ℝ→ℂ}
    (hf : ∀s∈Set.Icc (0:ℝ) 1,∀t∈Set.Icc (0:ℝ) 1,‖f s t‖≤U) : ‖avg f‖≤U := by
  have one {g : ℝ→ℂ} (h : ∀s∈Set.Icc (0:ℝ) 1,‖g s‖≤U) :
      ‖∫s in (0:ℝ)..1,g s‖≤U := by
    have b:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1) (C:=U) (f:=g) (fun s hs => h s (by
      rw [Set.uIoc_of_le zero_le_one] at hs;exact ⟨hs.1.le,hs.2⟩))
    simpa using b
  exact one (fun s hs=>one (hf s hs))

private theorem low_separated {M L : ℝ} (hM : M≠0) (hL : L≠0)
    {n : ℕ} (hn : 0<n) (P D : Finset ℕ) (a b : ℕ→ℂ)
    (pp : ∀p∈P,0<p) (dd : ∀d∈D,0<d) (x : ℝ) {k : ℤ} (hk : k≠0) :
    let F:=rectPhase P D (fun p=>a p*M/p) (fun d=>b d*L/d) k
    rectMode P D a b n x k=(n:ℂ)/(M*L)*avg (fun s t=>F (x+n*(s-t))) := by
  let c:=fun (p d : ℕ) => a p*M/p*(b d*L/d)
  let f:=fun (p d : ℕ) (s t : ℝ)=>c p d*phase (k*((x+n*(s-t))/(p*d:ℕ)))
  have cf (p d : ℕ) : Continuous (f p d).uncurry := by unfold f Function.uncurry phase;fun_prop
  have es : avg (fun s t=>∑p∈P,∑d∈D,f p d s t)=∑p∈P,∑d∈D,avg (f p d) := by
    rw [avg_sum P (fun p s t=>∑d∈D,f p d s t) (fun p _=>continuous_finsetSum D (fun d _=>cf p d))]
    apply sum_congr rfl
    intro p _
    exact avg_sum D (f p) (fun d _=>cf p d)
  change rectMode P D a b n x k=(n:ℂ)/(M*L)*avg (fun s t=>∑p∈P,∑d∈D,f p d s t)
  rw [es]
  simp only [rectMode,mul_sum]
  apply sum_congr rfl
  intro p hp;apply sum_congr rfl
  intro d hd
  rw [←low_eq_high hn (Nat.mul_pos (pp p hp) (dd d hd)) _ hk]
  unfold f lowMode
  rw [avg_mul]
  unfold avg c
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hM,Complex.ofReal_ne_zero.mpr hL]

theorem low_mode_bound {n : ℕ} (hn : 0<n) (P D : Finset ℕ) (a b : ℕ→ℂ)
    (pp : ∀p∈P,0<p) (dd : ∀d∈D,0<d) {k : ℤ} (hk : k≠0) {M L x U : ℝ}
    (mpos : 0<M) (lpos : 0<L)
    (estimate : ∀t∈Set.Icc (x-n) (x+n),
      ‖rectPhase P D (fun p=>a p*M/p) (fun d=>b d*L/d) k t‖≤U) :
    ‖rectMode P D a b n x k‖≤(n:ℝ)/(M*L)*U := by
  rw [low_separated mpos.ne' lpos.ne' hn P D a b pp dd x hk,norm_mul]
  have pos : 0≤(n:ℝ) := Nat.cast_nonneg _
  simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos mpos,abs_of_pos lpos,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply avg_norm
  intro s hs t ht
  apply estimate
  constructor
  · nlinarith only [mul_nonneg pos (sub_nonneg.mpr ht.2),mul_nonneg pos hs.1]
  · nlinarith only [mul_nonneg pos (sub_nonneg.mpr hs.2),mul_nonneg pos ht.1]

end
end LegendreP2.TentFourier
