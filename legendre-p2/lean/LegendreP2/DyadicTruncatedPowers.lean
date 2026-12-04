module

public import LegendreP2.DyadicPhaseScale

@[expose] public section

namespace LegendreP2.TentFourier
open Real
noncomputable section

def pow2 (x : ℝ) := (2:ℝ)^x
private theorem bp (x : ℝ) : 0<pow2 x := Real.rpow_pos_of_pos (by norm_num) _
private theorem times (x y : ℝ) : pow2 x*pow2 y=pow2 (x+y) := (Real.rpow_add (by norm_num) _ _).symm
private theorem divide (x y : ℝ) : pow2 x/pow2 y=pow2 (x-y) := (Real.rpow_sub (by norm_num) _ _).symm
private theorem square (x : ℝ) : (pow2 x)^2=pow2 (2*x) := by rw [pow_two,times];congr 1;ring
private theorem root (x : ℝ) : √(pow2 x)=pow2 (x/2) := by
  unfold pow2;rw [Real.sqrt_eq_rpow,←Real.rpow_mul (by norm_num)];congr 1;ring

/-- Three normalized monomials, with the quarter-bit endpoints allowed.
Here h bounds the base-two logarithm of X from below. -/
theorem dyadic_units (p t j h : ℝ) :
    let d:=p+t
    let z:=pow2 (h/2)
    (pow2 d)^2/(pow2 j*z^2)=(pow2 ((2*d-j-h)/2))^2 ∧
    (pow2 d)^2*√(pow2 j/pow2 p)/(pow2 t*z*√z)=(pow2 ((8*d-4*t+2*j-2*p-3*h)/8))^2 ∧
    (pow2 d)^2*√(pow2 p/pow2 j)/(z^2*√z)=(pow2 ((8*d+2*p-2*j-5*h)/8))^2 := by
  dsimp only
  constructor
  · simp only [square,times,divide];congr 1;ring
  constructor <;> simp only [square,divide,root,times] <;> congr 1 <;> ring

def truncatedPrice (p t j h a b : ℝ) :=
  let d:=p+t
  (2.55*pow2 ((2*d-j-h)/2))^2+
    (8.10*√a*pow2 ((8*d-4*t+2*j-2*p-3*h)/8))^2+
    (26.20*√b*pow2 ((8*d+2*p-2*j-5*h)/8))^2

private theorem constants {N R U W S a b T : ℝ} (n0 : 0≤N) (u0 : 0≤U)
    (w0 : 0≤W) (s0 : 0<S) (a0 : 0≤a) (b0 : 0≤b) (t0 : 0<T) :
    2.55*(2.55*(N/R)+3.05*((N*(3*2.794)*a*U/T)*(1.006*√S))+
      4.256*((N*(16*2.794)*b*W)*(1.41422/√S)))≤
    N*(2.55^2/R+8.10^2*a*U*√S/T+26.20^2*b*W/√S) := by
  have hi := mul_le_mul_of_nonneg_right (show (2.55*3.05*3*2.794*1.006:ℝ)≤8.10^2 by norm_num)
    (show 0≤N*a*U*√S/T by positivity)
  have lo := mul_le_mul_of_nonneg_right (show (2.55*4.256*16*2.794*1.41422:ℝ)≤26.20^2 by norm_num)
    (show 0≤N*b*W/√S by positivity)
  ring_nf at hi lo ⊢
  linarith only [hi,lo]

private theorem at_lower {S z D R T U W a b : ℝ} (h : z≤S) (z0 : 0<z)
    (r0 : 0<R) (t0 : 0<T) (u0 : 0≤U) (w0 : 0≤W) (a0 : 0≤a) (b0 : 0≤b) :
    D^2*(2.55^2/R+8.10^2*a*U*√S/T+26.20^2*b*W/√S)/S^2 ≤
    2.55^2*(D^2/(R*z^2))+8.10^2*a*(D^2*U/(T*z*√z))+26.20^2*b*(D^2*W/(z^2*√z)) := by
  have s0:=z0.trans_le h
  have sr:=Real.sqrt_pos.mpr s0
  have zr:=Real.sqrt_pos.mpr z0
  have rt:=Real.sqrt_le_sqrt h
  have z2:=pow_le_pow_left₀ z0.le h 2
  have eq : D^2*(2.55^2/R+8.10^2*a*U*√S/T+26.20^2*b*W/√S)/S^2 =
      (2.55^2*D^2/R)/S^2+(8.10^2*a*D^2*U/T)/(S*√S)+(26.20^2*b*D^2*W)/(S^2*√S) := by
    field_simp [r0.ne',t0.ne',sr.ne',s0.ne'];ring_nf;rw [Real.sq_sqrt s0.le];ring
  rw [eq]
  calc
    _ ≤ (2.55^2*D^2/R)/z^2+(8.10^2*a*D^2*U/T)/(z*√z)+(26.20^2*b*D^2*W)/(z^2*√z) := by
      gcongr
    _ = _ := by ring

/-- Closing the half-moment estimate yields precisely the three powers
and constants used for the truncated-difference candidate. -/
theorem truncated_budget {S q a b : ℝ} (p t j h : ℝ) (q0 : 0≤q) (a0 : 0≤a) (b0 : 0≤b)
    (height : pow2 (h/2)≤S) :
    let D:=pow2 (p+t); let P:=pow2 p; let T:=pow2 t; let R:=pow2 j
    let N:=q*D^2
    √(2.55*(2.55*(N/R)+3.05*((N*(3*2.794)*a*√(R/P)/T)*(1.006*√S))+
      4.256*((N*(16*2.794)*b*√(P/R))*(1.41422/√S)))) ≤
      S*√(q*truncatedPrice p t j h a b) := by
  dsimp only
  let D:=pow2 (p+t)
  let T:=pow2 t
  let P:=pow2 p
  let R:=pow2 j
  let N:=q*D^2
  let z:=pow2 (h/2)
  have z0:=bp (h/2)
  have sp:=z0.trans_le height
  have cp:=constants (R:=R) (N:=N) (show 0≤N by dsimp [N];positivity) (Real.sqrt_nonneg (R/P))
    (Real.sqrt_nonneg (P/R)) sp a0 b0 (bp t)
  have u:=at_lower (D:=D) height z0 (bp j) (bp t) (Real.sqrt_nonneg (R/P)) (Real.sqrt_nonneg (P/R)) a0 b0
  obtain ⟨i,ii,iii⟩:=dyadic_units p t j h
  change D^2/(R*z^2)=_ at i
  change D^2*√(R/P)/(T*z*√z)=_ at ii
  change D^2*√(P/R)/(z^2*√z)=_ at iii
  rw [i,ii,iii] at u
  have num : D^2*(2.55^2/R+8.10^2*a*√(R/P)*√S/T+26.20^2*b*√(P/R)/√S)/S^2≤truncatedPrice p t j h a b := by
    apply u.trans_eq
    unfold truncatedPrice
    simp only [mul_pow,Real.sq_sqrt a0,Real.sq_sqrt b0]
  have u':= (div_le_iff₀ (sq_pos_of_pos sp)).mp num
  have bound:=mul_le_mul_of_nonneg_left u' q0
  rw [←mul_assoc] at bound
  have all:=cp.trans bound
  have pos : 0≤truncatedPrice p t j h a b := by unfold truncatedPrice;positivity
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg sp.le (Real.sqrt_nonneg _),?_⟩
  rw [mul_pow,Real.sq_sqrt (mul_nonneg q0 pos)]
  exact all.trans_eq (by ring)

end
end LegendreP2.TentFourier
