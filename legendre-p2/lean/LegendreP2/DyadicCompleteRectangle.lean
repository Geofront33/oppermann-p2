module

public import LegendreP2.DyadicCompleteFrequency
public import LegendreP2.DyadicTruncatedPowers
public import LegendreP2.DyadicFullModes

@[expose] public section

namespace LegendreP2.TentFourier
open Finset Real TruncatedDifference
noncomputable section

def completePrice (p t h ρ : ℝ) :=
  let e:=p+t
  2.55*pow2 ((2*e-p-h)/2)
    +5.50*√ρ*pow2 ((8*e-4*t-3*h)/8)
    +27.82*fourth ρ*pow2 ((8*e-5*h)/8)

private theorem complete_units (p t h : ℝ) :
    let e:=p+t; let P:=pow2 p; let T:=pow2 t; let z:=pow2 (h/2)
    P*T/(√P*z)=pow2 ((2*e-p-h)/2) ∧
    P*√T/(√z*fourth z)=pow2 ((8*e-4*t-3*h)/8) ∧
    P*T/(z*fourth z)=pow2 ((8*e-5*h)/8) := by
  have mult (x y : ℝ) : pow2 x*pow2 y=pow2 (x+y) := (Real.rpow_add (by norm_num) _ _).symm
  have divi (x y : ℝ) : pow2 x/pow2 y=pow2 (x-y) := (Real.rpow_sub (by norm_num) _ _).symm
  have root (x : ℝ) : √(pow2 x)=pow2 (x/2) := by
    unfold pow2;rw [Real.sqrt_eq_rpow,←Real.rpow_mul (by norm_num)];congr 1;ring
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> simp only [fourth,root,mult,divi] <;> congr 1 <;> ring

private theorem complete_budget {S ρ σ : ℝ} (p t h : ℝ) (rho : 0≤ρ)
    (height : pow2 (h/2)≤S) :
    let P:=pow2 p; let T:=pow2 t; let q:=√(ρ*σ)
    2.55*(q*(P*T/√P))+2.66*((q*(2*√ρ*P*√T))*(1.01*fourth S))+
      3.05*((q*(√(512/9:ℝ)*fourth ρ*P*T))*(1.2/fourth S)) ≤ S*(q*completePrice p t h ρ) := by
  dsimp only
  let P:=pow2 p
  let T:=pow2 t
  let z:=pow2 (h/2)
  let q:=√(ρ*σ)
  have tp : 0<T := by dsimp [T,pow2];positivity
  have pp : 0<P := by dsimp [P,pow2];positivity
  have zp : 0<z := by dsimp [z,pow2];positivity
  have sp:=zp.trans_le height
  have fp (v : ℝ) (vp : 0<v) : 0<fourth v :=sqrt_pos.mpr (sqrt_pos.mpr vp)
  have fr : 0≤fourth ρ := sqrt_nonneg _
  have q0 : 0≤q:=sqrt_nonneg _
  have sm:=sqrt_le_sqrt height
  have sq : √z*fourth z≤√S*fourth S := mul_le_mul sm (sqrt_le_sqrt sm) (fp _ zp).le (sqrt_nonneg _)
  have sl : z*fourth z≤S*fourth S :=mul_le_mul height (sqrt_le_sqrt sm) (fp _ zp).le sp.le
  obtain ⟨d,hiUnit,l⟩:=complete_units p t h
  have a0 : P*T/√P≤S*pow2 ((2*(p+t)-p-h)/2) := by
    apply (div_le_iff₀ sp).mp ?_ |>.trans_eq (mul_comm ..)
    exact (div_le_div_of_nonneg_left (by positivity) zp height).trans_eq (by rw [←d];ring)
  have a1 : P*√T*fourth S≤S*pow2 ((8*(p+t)-4*t-3*h)/8) := by
    apply (div_le_iff₀ sp).mp ?_ |>.trans_eq (mul_comm ..)
    have eq : P*√T*fourth S/S=P*√T/(√S*fourth S) := by
      field_simp [sp.ne',(fp _ sp).ne',(sqrt_pos.mpr sp).ne']
      unfold fourth;ring_nf;rw [sq_sqrt (sqrt_nonneg S),Real.mul_self_sqrt sp.le]
    rw [eq,←hiUnit]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos (sqrt_pos.mpr zp) (fp _ zp)) sq
  have a2 : P*T/fourth S≤S*pow2 ((8*(p+t)-5*h)/8) := by
    apply (div_le_iff₀ sp).mp ?_ |>.trans_eq (mul_comm ..)
    rw [div_div, mul_comm (fourth S),←l]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos zp (fp _ zp)) sl
  have hcap : 2.66*2*1.01≤(5.50:ℝ) := by norm_num
  have lcap : 3.05*√(512/9:ℝ)*1.2≤27.82 := by
    have ub : √(512/9:ℝ)≤7.6 := sqrt_le_iff.mpr (by norm_num)
    linarith only [ub]
  have ar:=mul_le_mul_of_nonneg_left a0 (show 0≤2.55*q by positivity)
  have br:=mul_le_mul hcap a1 (mul_nonneg (mul_nonneg pp.le (sqrt_nonneg T)) (fp S sp).le) (by norm_num)
  have cr:=mul_le_mul lcap a2 (div_nonneg (mul_nonneg pp.le tp.le) (fp S sp).le) (by norm_num)
  have br':=mul_le_mul_of_nonneg_left br (mul_nonneg q0 (sqrt_nonneg ρ))
  have cr':=mul_le_mul_of_nonneg_left cr (mul_nonneg q0 fr)
  change 2.55*(q*(P*T/√P))+2.66*(q*(2*√ρ*P*√T)*(1.01*fourth S))+
    3.05*(q*(√(512/9:ℝ)*fourth ρ*P*T)*(1.2/fourth S))≤S*(q*completePrice p t _ ρ)
  unfold completePrice
  ring_nf at ar br' cr' ⊢
  linarith only [ar,br',cr']

theorem complete_rectangle {n p t : ℕ} (big : 200≤n) (A B : Finset ℕ) (u v : ℕ→ℝ)
    (asub : A⊆Ico (2^t) (2*2^t)) (bsub : B⊆Ico (2^p) (2*2^p))
    (ab : ∀m∈A,|u m|≤1) (bb : ∀l∈B,|v l|≤1) {ρ σ h : ℝ} (rho : 0≤ρ) (sigma : 0≤σ)
    (ac : (A.card:ℝ)≤σ*(2:ℝ)^t) (bc : (B.card:ℝ)≤ρ*(2:ℝ)^p)
    (height : pow2 (h/2)≤windowScale n) :
    |DyadicBlockMachine.rectangle n A B u v|≤windowScale n*(√(ρ*σ)*completePrice p t h ρ) := by
  let T:=(2:ℝ)^t
  let P:=(2:ℝ)^p
  let q:=√(ρ*σ)
  have p0 : 0<P := by dsimp [P];positivity
  have t0 : 0<T := by dsimp [T];positivity
  have q0 : 0≤q:=sqrt_nonneg _
  have f0 : 0≤fourth ρ:=sqrt_nonneg _
  have axes (e : ℕ) (X : Finset ℕ) (sub : X⊆Ico (2^e) (2*2^e)) (x : ℕ) (hx : x∈X) :
      (2:ℝ)^e≤x ∧ (x:ℝ)≤2*(2:ℝ)^e := by
    obtain ⟨lo,hi⟩:=mem_Ico.mp (sub hx);exact ⟨by exact_mod_cast lo,by exact_mod_cast hi.le⟩
  have g:=from_complete big A B u v t0 p0 (axes _ _ asub) (axes _ _ bsub) ab bb
    (A:=q*(P*T/√P)) (B:=q*(2*√ρ*P*√T)) (C:=q*(√(512/9:ℝ)*fourth ρ*P*T)) (by positivity) (by positivity) (by positivity)
    (fun f g af bg k hk y hy=>by
      have yp : 0<y := by have :=hy.1;have hn : (0:ℝ)<n:=Nat.cast_pos.mpr (by omega);nlinarith only [this,sq_pos_of_pos hn]
      have nz:=mul_ne_zero (Int.cast_ne_zero (α:=ℝ).mpr hk) yp.ne'
      let F:=|(k:ℝ)| *y/(T*P)
      have pos : 0<F := div_pos (mul_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hk)) yp) (mul_pos t0 p0)
      have fe : modeSize (2^t) (2^p) ((k:ℝ)*y)=F := by simp [modeSize,F,T,P,abs_mul,abs_of_pos yp]
      have mode:=full_mode_normalized (T:=2^t) (P:=2^p) (by positivity) (by positivity) A B f g asub bsub af bg nz rho sigma
        (by simpa using ac) (by simpa using bc)
      dsimp only at mode
      rw [fe,←fourth_rpow rho,←fourth_rpow pos.le] at mode
      push_cast at mode
      apply mode.trans_eq
      change q*(P*T/√P+2*√ρ*P*√T*fourth F+√(512/9:ℝ)*fourth ρ*P*T/fourth F)=_
      change _=q*(P*T/√P)+q*(2*√ρ*P*√T)*fourth F+(q*(√(512/9:ℝ)*fourth ρ*P*T))/fourth F
      ring)
  have budget:=complete_budget (σ:=σ) p t h rho height
  dsimp only at budget
  simp only [pow2,Real.rpow_natCast] at budget
  exact g.trans budget

end
end LegendreP2.TentFourier
