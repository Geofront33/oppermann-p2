module

public import LegendreP2.DyadicFullDifference

@[expose] public section

namespace LegendreP2.TruncatedDifference
open Real
noncomputable section

theorem sqrt_sqrt_quarter {x : ℝ} (h : 0≤x) : sqrt (sqrt x)=x^(1/4:ℝ) := by
  rw [sqrt_eq_rpow,sqrt_eq_rpow,←rpow_mul h];norm_num

/-- The three separated frequency terms for the fully expanded support. -/
theorem full_density {P T J K F ρ σ V : ℝ} (p : 0<P) (t : 0<T) (f : 0<F)
    (rho : 0≤ρ) (sigma : 0≤σ) (jp : 0≤J) (kp : 0≤K) (j : J≤σ*T) (k : K≤ρ*P)
    (bound : V^2≤J*(K*T+4*sqrt F*K^2+((512/9:ℝ)*T*sqrt P/sqrt F)*K*sqrt K)) :
    V≤sqrt (ρ*σ)*(P*T/sqrt P+2*sqrt ρ*P*sqrt T*F^(1/4:ℝ)+
      sqrt (512/9:ℝ)*ρ^(1/4:ℝ)*P*T/F^(1/4:ℝ)) := by
  let mass:=sqrt (ρ*σ)
  let diag:=mass*(P*T/sqrt P)
  let high:=mass*(2*sqrt ρ*P*sqrt T*sqrt (sqrt F))
  let low:=mass*(sqrt (512/9:ℝ)*sqrt (sqrt ρ)*P*T/sqrt (sqrt F))
  have dens : V^2≤σ*T*((ρ*P)*T+4*sqrt F*(ρ*P)^2+((512/9:ℝ)*T*sqrt P/sqrt F)*(ρ*P)*sqrt (ρ*P)) := by
    apply bound.trans
    gcongr
  have ms : mass^2=ρ*σ:=sq_sqrt (mul_nonneg rho sigma)
  have diagSq : diag^2=σ*T*((ρ*P)*T) := by
    unfold diag;rw [mul_pow,ms,div_pow,sq_sqrt p.le];field_simp <;> ring
  have highSq : high^2=σ*T*(4*sqrt F*(ρ*P)^2) := by
    unfold high
    simp only [mul_pow,ms,sq_sqrt rho,sq_sqrt t.le,sq_sqrt (sqrt_nonneg F)]
    ring
  have lowSq : low^2=σ*T*(((512/9:ℝ)*T*sqrt P/sqrt F)*(ρ*P)*sqrt (ρ*P)) := by
    unfold low
    simp only [mul_pow,div_pow,ms,sq_sqrt (by norm_num : (0:ℝ)≤512/9),sq_sqrt (sqrt_nonneg ρ),
      sq_sqrt (sqrt_nonneg F),sqrt_mul rho]
    have sf:=sqrt_pos.mpr f
    field_simp
    ring_nf;simp only [sq_sqrt p.le]
  have form : V^2≤diag^2+high^2+low^2 := by rw [diagSq,highSq,lowSq];linarith only [dens]
  have md : 0≤diag:=by dsimp only [diag,mass];positivity
  have mh : 0≤high:=by dsimp only [high,mass];positivity
  have ml : 0≤low:=by dsimp only [low,mass];positivity
  have total : V≤diag+high+low := by
    have sq : V^2≤(diag+high+low)^2 := by nlinarith only [form,mul_nonneg md mh,mul_nonneg mh ml,mul_nonneg md ml]
    exact le_of_not_gt (fun h=>not_lt_of_ge sq (pow_lt_pow_left₀ h (by positivity) (by decide)))
  rw [←sqrt_sqrt_quarter f.le,←sqrt_sqrt_quarter rho]
  apply total.trans_eq
  dsimp [diag,high,low,mass];ring

end
end LegendreP2.TruncatedDifference
