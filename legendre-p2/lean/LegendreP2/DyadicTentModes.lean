module

public import LegendreP2.DyadicTentFourier
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace LegendreP2.TentFourier
open Bilinear MeasureTheory intervalIntegral
noncomputable section

private theorem phase_add (x y : ℝ) : phase (x+y)=phase x*phase y := by
  unfold phase
  rw [←Complex.exp_add]
  congr 1;push_cast;ring

private theorem phase_zero : phase 0=1 := by simp [phase]

private def freq (u : ℝ) : ℂ := 2*Real.pi*Complex.I*u

private theorem freq_ne {u : ℝ} (h : u≠0) : freq u≠0 := by
  unfold freq;apply mul_ne_zero _ (Complex.ofReal_ne_zero.mpr h)
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

private theorem integral_phase {u : ℝ} (h : u≠0) :
    (∫ t in (0:ℝ)..1,phase (u*t))=(phase u-1)/freq u := by
  have e:=integral_exp_mul_complex (a:=0) (b:=1) (freq_ne h)
  simp only [Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,Complex.exp_zero] at e
  convert! e using 1
  · apply intervalIntegral.integral_congr;intro t _
    unfold phase freq;push_cast;congr 1;ring
  · unfold phase freq;push_cast;congr 3;ring

/-- Averaging a reciprocal phase over two unit intervals gives the triangular
window; the difference of the two variables has density 1−|s|. -/
theorem average_phase (x : ℝ) {u : ℝ} (hu : u≠0) :
    (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1,phase (x+u*(s-t))) =
      (2*phase x-phase (x+u)-phase (x-u))/(4*(Real.pi:ℂ)^2*(u:ℂ)^2) := by
  have inside (s t : ℝ) : phase (x+u*(s-t))=phase x*phase (u*s)*phase (-u*t) := by
    rw [←phase_add,←phase_add];congr 1;ring
  simp_rw [inside,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,integral_phase hu,integral_phase (neg_ne_zero.mpr hu)]
  have neg : freq (-u) = -freq u := by simp [freq]
  have pair : phase u*phase (-u)=1 := by rw [←phase_add,add_neg_cancel,phase_zero]
  rw [neg,phase_add,sub_eq_add_neg x u,phase_add]
  unfold freq
  have pi0 : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have u0 : (u:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hu
  field_simp [pi0,u0,Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  linear_combination (norm:=ring_nf) -4*(phase x)*pair

def highMode (n d : ℕ) (c : ℝ) (k : ℤ) :=
  (d:ℂ)/(4*(Real.pi:ℂ)^2*(k:ℂ)^2*n)*
    (2*phase (k*(c/d))-phase (k*((c+n)/d))-phase (k*((c-n)/d)))

def lowMode (n d : ℕ) (c : ℝ) (k : ℤ) :=
  (n:ℂ)/d*(∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1,phase (k*((c+n*(s-t))/d)))

theorem low_eq_high {n d : ℕ} (hn : 0<n) (hd : 0<d) (c : ℝ) {k : ℤ} (hk : k≠0) :
    lowMode n d c k=highMode n d c k := by
  have u0 : (k:ℝ)*n/d≠0 := div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hk) (Nat.cast_ne_zero.mpr hn.ne')) (Nat.cast_ne_zero.mpr hd.ne')
  unfold lowMode highMode
  simp_rw [show ∀s t : ℝ,(k:ℝ)*((c+n*(s-t))/d)=k*(c/d)+(k*n/d)*(s-t) by intros;ring]
  rw [average_phase _ u0]
  rw [show (k:ℝ)*(c/d)+k*n/d=k*((c+n)/d) by ring,show (k:ℝ)*(c/d)-k*n/d=k*((c-n)/d) by ring]
  push_cast
  have nn : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  have dd : (d:ℂ)≠0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp

/-- The frequency cutoff can be chosen per rectangle. Only the high formula
is used at zero, where it vanishes. -/
theorem mixed_series {n d : ℕ} (hn : 0<n) (hd : 0<d) (useLow : ℤ→Prop) [DecidablePred useLow] :
    let c:=(n:ℝ)^2+n
    HasSum (fun k : ℤ=>if k≠0 ∧ useLow k then lowMode n d c k else highMode n d c k)
      (DyadicBlockMachine.discrepancy n d:ℂ) := by
  have e (c : ℝ) (k : ℤ) : (if k≠0 ∧ useLow k then lowMode n d c k else highMode n d c k)=highMode n d c k := by
    split_ifs with h
    · exact low_eq_high hn hd c h.1
    · rfl
  simp only [e]
  exact discrepancy_series hn hd

end
end LegendreP2.TentFourier
