module

public import LegendreP2.Tail
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace LegendreP2.FullScore
open Real
noncomputable section

def comparisons (L : ℝ) := 1.5+log (4*L)/2

def coefficient (L j : ℝ) :=
  (L/4)*2.63*L*(24*55*(0.064*L)^2*j^3+2*(44+2.4*L)*j)

def envelope (L : ℝ) := coefficient L (comparisons L)*exp (-L/58)

private theorem comparisons_start : comparisons 2500≤6.11 := by
  have t : (10:ℝ)≤exp 2.305 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x:=2.305) (by norm_num) 12)
    norm_num [Finset.sum_range_succ,Nat.factorial_succ]
  have u : log (10:ℝ)≤2.305 := (Real.log_le_iff_le_exp (by norm_num)).mpr t
  unfold comparisons
  rw [show 4*(2500:ℝ)=(10:ℝ)^4 by norm_num,Real.log_pow]
  linarith only [u]

private theorem endpoint : coefficient 2500 6.11*exp (-2500/58)<0.0061 := by
  let r:ℝ:=2500/(58*64)
  have h : (1.961:ℝ)≤exp r := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x:=r) (by norm_num [r]) 7)
    norm_num [r,Finset.sum_range_succ,Nat.factorial_succ]
  have high:=pow_le_pow_left₀ (by norm_num : 0≤(1.961:ℝ)) h 64
  rw [←exp_nat_mul] at high
  have eq : (-2500/58:ℝ)=-((64:ℕ)*r) := by norm_num [r]
  rw [eq,exp_neg,←div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left high (by norm_num))
  norm_num [coefficient]

/-- Relative to any lower endpoint, each factor of L or of the Fourier
comparison norm grows at most linearly in L/L₀. -/
theorem comparison_ratio {a L : ℝ} (ha : 1≤a) (hL : a≤L) :
    comparisons L≤comparisons a*(L/a) := by
  have ap : 0<a:=by linarith
  have p : 0<L/a:=div_pos (by linarith) ap
  have u : 1≤L/a := (one_le_div ap).mpr hL
  have ca : 0.5≤comparisons a:=by
    unfold comparisons
    have h:=Real.log_nonneg (show 1≤4*a by linarith)
    linarith
  have logid : log (4*L)=log (4*a)+log (L/a) := by
    rw [←Real.log_mul (by positivity) p.ne'];congr 1;field_simp
  unfold comparisons
  rw [logid]
  have lg:=Real.log_le_sub_one_of_pos p
  change 0.5≤1.5+log (4*a)/2 at ca
  nlinarith only [lg,mul_nonneg (sub_nonneg.mpr ca) (sub_nonneg.mpr u)]

private theorem grows {a L : ℝ} (ha : 1≤a) (hL : a≤L) :
    coefficient L (comparisons L)≤coefficient a (comparisons a)*(L/a)^7 := by
  let x:=L/a
  have ap : 0<a:=by linarith
  have hx : 1≤x:=(one_le_div ap).mpr hL
  have ca : 0≤comparisons a:=by
    unfold comparisons;have p:=Real.log_nonneg (show 1≤4*a by linarith);linarith
  have cl : 0≤comparisons L:=by
    unfold comparisons;have p:=Real.log_nonneg (show 1≤4*L by linarith);linarith
  have first:=comparison_ratio ha hL
  change comparisons L≤comparisons a*x at first
  have iden : L=a*x := by dsimp [x];field_simp
  have size : 44+2.4*L≤(44+2.4*a)*x:=by nlinarith only [iden,hx]
  have p47 : x^4≤x^7:=pow_le_pow_right₀ hx (by decide)
  unfold coefficient
  calc
    _ ≤ (a*x/4)*2.63*(a*x)*(24*55*(0.064*(a*x))^2*(comparisons a*x)^3+
        2*((44+2.4*a)*x)*(comparisons a*x)) := by
      rw [←iden]
      have lp : 0<L:=by linarith
      gcongr
    _ = (a/4*2.63*a*24*55*(0.064*a)^2*(comparisons a)^3)*x^7+
        (a/4*2.63*a*2*(44+2.4*a)*(comparisons a))*x^4 := by ring
    _ ≤ _ := by
      change _≤(a/4*2.63*a*(24*55*(0.064*a)^2*(comparisons a)^3+2*(44+2.4*a)*comparisons a))*x^7
      nlinarith only [mul_le_mul_of_nonneg_left p47 (show 0≤a/4*2.63*a*2*(44+2.4*a)*comparisons a by positivity)]

/-- Beyond log-height 2500 the degree-seven growth is absorbed by the exponential. -/
theorem envelope_decay {a L : ℝ} (ha : 2500≤a) (hL : a≤L) :
    envelope L ≤ envelope a * exp (-(L-a)/70) := by
  have ap : 0<a:=by linarith
  have p:=grows (by linarith : 1≤a) hL
  have bound : L/a≤exp ((L-a)/a) := by
    have b:=Real.add_one_le_exp ((L-a)/a)
    rwa [show (L-a)/a+1=L/a by field_simp;ring] at b
  have ep:=pow_le_pow_left₀ (div_nonneg (by linarith) ap.le) bound 7
  rw [←exp_nat_mul] at ep
  have decline : 7*((L-a)/a)+(-L/58)≤ -a/58 + (-(L-a)/70) := by
    have d:=div_le_div_of_nonneg_left (sub_nonneg.mpr hL) (by norm_num : (0:ℝ)<2500) ha
    linarith only [d,hL]
  have j0 : 0≤comparisons a:=by
    unfold comparisons;have h:=Real.log_nonneg (show 1≤4*a by linarith);linarith
  have c0 : 0≤coefficient a (comparisons a):=by unfold coefficient;positivity
  unfold envelope
  calc
    _ ≤ coefficient a (comparisons a)*exp (7*((L-a)/a))*exp (-L/58) :=
      mul_le_mul_of_nonneg_right (p.trans (mul_le_mul_of_nonneg_left ep c0)) (exp_pos _).le
    _ = coefficient a (comparisons a)*exp (7*((L-a)/a)+(-L/58)) := by rw [exp_add];ring
    _ ≤ coefficient a (comparisons a)*exp (-a/58 + (-(L-a)/70)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr decline) c0
    _ = _ := by rw [exp_add, mul_assoc]

theorem antitone : AntitoneOn envelope (Set.Ici 2500) := by
  intro a ha L _ hL
  change 2500≤a at ha
  have log_nonneg := Real.log_nonneg (show 1≤4*a by linarith)
  have j : 0≤comparisons a := by unfold comparisons; linarith
  have nonneg : 0≤envelope a := by unfold envelope coefficient; positivity
  apply (envelope_decay ha hL).trans
  exact mul_le_of_le_one_right nonneg (exp_le_one_iff.mpr (by linarith))


theorem envelope_lt {L : ℝ} (hL : 2500≤L) : envelope L<0.0061 := by
  have start:=antitone (a:=2500) (b:=L) (show (2500:ℝ)≤2500 from le_rfl) hL hL
  apply lt_of_le_of_lt start
  apply lt_of_le_of_lt _ endpoint
  unfold envelope coefficient
  have h:=comparisons_start
  have c0 : 0≤comparisons 2500:=by unfold comparisons;exact add_nonneg (by norm_num) (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
  gcongr

theorem envelope_after_3000 {L : ℝ} (hL : 3000≤L) : envelope L < 0.00001 := by
  have large : (610:ℝ) ≤ exp 7 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x:=7) (by norm_num) 8)
    norm_num [Finset.sum_range_succ,Nat.factorial_succ]
  calc
    envelope L ≤ envelope 2500 * exp (-(L-2500)/70) :=
      envelope_decay le_rfl (by linarith)
    _ < 0.0061 * exp (-(L-2500)/70) :=
      mul_lt_mul_of_pos_right (envelope_lt le_rfl) (exp_pos _)
    _ ≤ 0.0061 * exp (-7) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
    _ ≤ 0.00001 := by
      rw [exp_neg, ←div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
      linarith only [large]

end
end LegendreP2.FullScore
