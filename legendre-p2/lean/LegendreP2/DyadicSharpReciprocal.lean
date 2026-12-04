module

public import LegendreP2.DyadicSmallSpread
public import LegendreP2.Bilinear

@[expose] public section

namespace LegendreP2.TruncatedDifference
open Bilinear Finset Real
open scoped ComplexConjugate
noncomputable section

/-- The exact image width of the first reciprocal differences permits the
constant 8/3 on both sides of the small-derivative split. -/
theorem sharp_reciprocal {T : ℕ} (tp : 0<T) {C : ℝ} (cp : 0<C) :
    ‖innerSum T C‖ ≤ (8/3:ℝ)*((3/2:ℝ)*sqrt (C/T)+4*T/sqrt (C/T)) := by
  let t:=(T:ℝ)
  let f:=fun m : ℕ=>C/(m:ℝ)
  let lam:=C/(4*t^3)
  let V:=3*C/(4*t^2)
  let s:=sqrt lam
  have t0 : 0<t:=by dsimp [t];exact_mod_cast tp
  have lp : 0<lam:=by dsimp [lam];positivity
  have sp : 0<s:=sqrt_pos.mpr lp
  have ss : s^2=lam:=sq_sqrt lp.le
  have bridge : 3*lam*t=V := by dsimp [lam,V];field_simp <;> ring
  have width : (f (2*T-1+1)-f (2*T-1))-(f (T-1+1+1)-f (T-1+1))≤V := by
    have fstep {m : ℕ} (h : 0<m) : f (m+1)-f m= -C/((m:ℝ)*(m+1)) := by
      have mp:(0:ℝ)<m:=by exact_mod_cast h
      dsimp [f];push_cast;field_simp;ring
    rw [fstep (by omega : 0<2*T-1),fstep (by omega : 0<T-1+1)]
    have a : ((2*T-1:ℕ):ℝ)+1=2*t := by rw [Nat.cast_sub (by omega)];push_cast;dsimp only [t];ring
    have b : ((T-1+1:ℕ):ℝ)=t := by rw [show T-1+1=T by omega]
    have p : 0<((2*T-1:ℕ):ℝ):=by exact_mod_cast (show 0<2*T-1 by omega)
    rw [b]
    have lower := div_le_div_of_nonneg_left cp.le (show 0<t*t by positivity)
       (show t*t≤t*(t+1) by nlinarith)
    have upper := div_le_div_of_nonneg_left cp.le
       (show 0<((2*T-1:ℕ):ℝ)*(((2*T-1:ℕ):ℝ)+1) by positivity)
       (show ((2*T-1:ℕ):ℝ)*(((2*T-1:ℕ):ℝ)+1)≤(2*t)*(2*t) by nlinarith only [a,t0])
    have exactV : C/(t*t)-C/((2*t)*(2*t))=V:=by unfold V;field_simp;ring
    simp only [neg_div] at *
    linarith only [lower,upper,exactV]
  have step (m : ℕ) (h : T-1<m) (l : m<2*T-1) :
      lam≤(f (m+1+1)-f (m+1))-(f (m+1)-f m) := by
    have mt : (m:ℝ)+2≤2*t := by dsimp only [t];exact_mod_cast (show m+2≤2*T by omega)
    have mp : (0:ℝ)<m:=by exact_mod_cast (show 0<m by omega)
    have prod : (m:ℝ)*(m+1)*(m+2)≤(2*t)^3 := by
      calc
        _≤(2*t)*(2*t)*(2*t) := by gcongr <;> linarith
        _=_:=by ring
    have eqn : (f (m+1+1)-f (m+1))-(f (m+1)-f m)=2*C/((m:ℝ)*(m+1)*(m+2)) := by
      dsimp only [f];push_cast;field_simp;ring
    rw [eqn]
    dsimp [lam];rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left prod cp.le]
  have sets : Ioc (T-1) (2*T-1)=Ico T (2*T) := by ext q;simp only [mem_Ioc,mem_Ico];omega
  have major : ‖innerSum T C‖ ≤ ((8/3:ℝ)/s)*(V+2) := by
    by_cases small : s≤1/8
    · have h:=small_spread (a:=T-1) (b:=2*T-1) (δ:=s/2) (by omega) lp (by positivity) (by linarith) step width
      rw [sets] at h
      change ‖innerSum T C‖≤_ at h
      apply h.trans
      have ident : 2/(3*(s/2))+2*(s/2/lam)+2=(7/3+2*s)/s := by rw [←ss];field_simp;ring
      rw [ident,mul_comm]
      apply mul_le_mul_of_nonneg_right _ (by dsimp [V];positivity)
      apply div_le_div_of_nonneg_right _ sp.le
      linarith
    · have triv : ‖innerSum T C‖≤t := by
        unfold innerSum;apply (norm_sum_le ..).trans; simp [phase_norm,t,two_mul]
      apply triv.trans
      have sb : (1/8:ℝ)≤s:=by linarith
      have lower:=mul_le_mul_of_nonneg_right sb (mul_nonneg sp.le t0.le)
      rw [div_mul_eq_mul_div,le_div_iff₀ sp,←bridge,←ss]
      field_simp
      nlinarith only [lower]
  let z:=sqrt (C/t)
  have zp : 0<z:=sqrt_pos.mpr (div_pos cp t0)
  have zz : z^2=C/t:=sq_sqrt (div_pos cp t0).le
  have root : s=z/(2*t) := by
    dsimp only [s]
    have ident : (z/(2*t))^2=lam := by rw [div_pow,zz];unfold lam;field_simp;ring
    rw [←ident,sqrt_sq (by positivity)]
  apply major.trans_eq
  change ((8/3:ℝ)/s)*(V+2)=(8/3:ℝ)*(3/2*z+4*t/z)
  rw [root]
  have mult : z^2*t=C := by rw [zz];field_simp
  dsimp only [V];field_simp;nlinarith only [mult]

theorem negative_inner (T : ℕ) (C : ℝ) : ‖innerSum T (-C)‖=‖innerSum T C‖ := by
  have phaseNeg (s : ℝ) : phase (-s)=conj (phase s) := by
    have h:=phase_difference 0 s
    simpa only [zero_sub,phase, mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul] using h.symm
  rw [←Complex.norm_conj (innerSum T C)]
  simp only [innerSum,map_sum,neg_div,phaseNeg]

end
end LegendreP2.TruncatedDifference
