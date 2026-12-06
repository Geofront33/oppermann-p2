import OppermannP2.Analytic.D9AffineDecay
import Mathlib.Analysis.Real.Sqrt

/-! A common endpoint majorant for weighted D6 moment groups. -/

namespace OppermannP2.D8AffineMoments

open Finset Real

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 250000

/-- Weighted Cauchy--Schwarz with two independently chosen moments. -/
theorem weighted_cauchy {ι : Type*} (s : Finset ι) (w u v : ι → ℝ)
    (wn : ∀ i, 0 ≤ w i) (un : ∀ i, 0 ≤ u i) (vn : ∀ i, 0 ≤ v i) :
    (∑ i∈s, w i*√(u i*v i)) ≤ √(∑ i∈s, w i*u i)*√(∑ i∈s, w i*v i) := by
  have cmp := Real.sum_sqrt_mul_sqrt_le (s:=s) (f:=fun i => w i*u i) (g:=fun i => w i*v i)
    (fun i => mul_nonneg (wn i) (un i)) (fun i => mul_nonneg (wn i) (vn i))
  refine (le_of_eq (sum_congr rfl (fun i _ => ?_))).trans cmp
  rw [sqrt_mul (un i),sqrt_mul (wn i),sqrt_mul (wn i)]
  rw [show √(w i)*√(u i)*(√(w i)*√(v i)) = (√(w i))^2*(√(u i)*√(v i)) by ring,
    sq_sqrt (wn i)]

/-- The common tangent to the geometric mean of two affine moments. -/
def tangent (A B C D x : ℝ) : ℝ := √(A*C)*(1+(B/A+D/C)*x/2)

theorem tangent_upper {A B C D x : ℝ} (pa : 0 < A) (pc : 0 < C)
    (nb : 0 ≤ B) (nd : 0 ≤ D) (nx : 0 ≤ x) :
    √((A+B*x)*(C+D*x)) ≤ tangent A B C D x := by
  let u := 1+B/A*x
  let v := 1+D/C*x
  have un : 0 ≤ u := by dsimp [u]; positivity
  have vn : 0 ≤ v := by dsimp [v]; positivity
  have prod : (A+B*x)*(C+D*x) = A*C*(u*v) := by
    dsimp [u,v]
    field_simp [pa.ne',pc.ne']
  have amgm : √(u*v) ≤ (u+v)/2 := by
    exact sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [sq_nonneg (u-v)]⟩
  rw [prod,sqrt_mul (by positivity : 0 ≤ A*C)]
  refine (mul_le_mul_of_nonneg_left amgm (sqrt_nonneg _)).trans_eq ?_
  dsimp [u,v,tangent]
  ring

/-- The tangent times any of the decaying D6 factors is convex when the
relative slope of each moment is at most half the exponential decay rate. -/
theorem tangent_decay_convex {A B C D rate k : ℝ} (pa : 0 < A) (pc : 0 < C)
    (nb : 0 ≤ B) (nd : 0 ≤ D) (decay : 0 < rate)
    (sl : B ≤ k*A) (sr : D ≤ k*C) (room : 2*k ≤ rate) :
    ConvexOn ℝ (Set.Ici 0) (fun x => tangent A B C D x*exp (-rate*x)) := by
  let base := √(A*C)
  let slope := base*((B/A+D/C)/2)
  have bn : 0 ≤ base := sqrt_nonneg _
  have sn : 0 ≤ slope := by dsimp [slope,base]; positivity
  have left : B/A ≤ k := (div_le_iff₀ pa).2 sl
  have right : D/C ≤ k := (div_le_iff₀ pc).2 sr
  have threshold : 2*slope ≤ rate*base := by
    dsimp only [slope]
    have h := mul_le_mul_of_nonneg_right (show B/A+D/C ≤ rate by linarith only [left,right,room]) bn
    nlinarith only [h]
  have key := D9Terminal.convexOn_affine_decay sn decay threshold
  convert key using 1
  funext x
  dsimp [base,slope,tangent]
  ring

/-- The integer square-root enclosure and rounded slope give an affine
upper bound without any height-dependent square-root calculations. -/
theorem rounded_tangent_upper {A B C D lo hi slope x : ℝ} (pa : 0 < A) (pc : 0 < C)
    (nb : 0 ≤ B) (nd : 0 ≤ D) (nx : 0 ≤ x) (lop : 0 < lo) (hin : 0 ≤ hi)
    (loSquare : lo^2 ≤ A*C) (hiSquare : A*C ≤ hi^2)
    (slopeBound : B*C+A*D ≤ 2*lo*slope) :
    √((A+B*x)*(C+D*x)) ≤ hi+slope*x := by
  have low : lo ≤ √(A*C) := le_sqrt_of_sq_le loSquare
  have high : √(A*C) ≤ hi := sqrt_le_iff.mpr ⟨hin,hiSquare⟩
  have mul : √(A*C)*√(A*C)=A*C := mul_self_sqrt (by positivity)
  have product_pos : 0 < √(A*C) := sqrt_pos.2 (mul_pos pa pc)
  have slope_nonneg : 0 ≤ slope := by
    by_contra not_nonneg
    have h := mul_neg_of_pos_of_neg (show 0<2*lo by positivity) (lt_of_not_ge not_nonneg)
    linarith only [h,slopeBound, mul_nonneg nb pc.le,mul_nonneg pa.le nd]
  have cs : √(A*C)*((B/A+D/C)/2) = (B*C+A*D)/(2*√(A*C)) := by
    field_simp [pa.ne',pc.ne',product_pos.ne']
    nlinarith only [mul, congrArg (·*(B*C+A*D)) mul]
  have slope_le : (B*C+A*D)/(2*√(A*C)) ≤ slope := by
    apply (div_le_iff₀ (by positivity : 0<2*√(A*C))).2
    nlinarith only [slopeBound,mul_le_mul_of_nonneg_right low slope_nonneg]
  refine (tangent_upper pa pc nb nd nx).trans ?_
  unfold tangent
  nlinarith only [high,mul_le_mul_of_nonneg_right slope_le nx,
    show √(A*C)*(1+(B/A+D/C)*x/2) = √(A*C)+(B*C+A*D)/(2*√(A*C))*x by rw [←cs]; ring]

#print axioms weighted_cauchy
#print axioms tangent_upper
#print axioms tangent_decay_convex
#print axioms rounded_tangent_upper

end
end OppermannP2.D8AffineMoments
