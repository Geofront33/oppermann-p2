module

public import LegendreP2.DyadicFrequencyBalance

@[expose] public section

namespace LegendreP2.TentFourier
open Finset Real
noncomputable section

theorem quarter_moments {t : ℝ} (ht : 0<t) :
    moment t (1/4)≤2.66 ∧ moment t (-1/4)≤3.05 := by
  let c:=(2:ℝ)/π
  have cp : 0<c := by dsimp [c];positivity
  have cap : c≤2/3.1415 := by dsimp [c];gcongr;exact Real.pi_gt_d4.le
  have h1 : √c≤0.79791 := by nlinarith [Real.sq_sqrt cp.le,Real.sqrt_nonneg c]
  have h2 : √(√c)≤0.89327 := by nlinarith [Real.sq_sqrt (Real.sqrt_nonneg c),Real.sqrt_nonneg (√c)]
  have q : c^(1/4:ℝ)=√(√c) := by rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul cp.le];norm_num
  have p:=(moment_bound (e:=1/4) ht (by norm_num) (by norm_num)).2
  have m:=(moment_bound (e:=-1/4) ht (by norm_num) (by norm_num)).2
  change _≤2*c^((1/4:ℝ)+1)*_ at p
  change _≤2*c^((-1/4:ℝ)+1)*_ at m
  rw [Real.rpow_add_one cp.ne',q] at p
  rw [show (-1/4:ℝ)+1=1/4+1/2 by norm_num,Real.rpow_add cp,q,←Real.sqrt_eq_rpow] at m
  norm_num at p m
  constructor
  · linarith only [p,mul_le_mul h2 cap cp.le (by norm_num)]
  · linarith only [m,mul_le_mul h2 h1 (Real.sqrt_nonneg c) (by norm_num)]

def linearShape (A B C s : ℝ) := A+B*s^(1/4:ℝ)+C*s^(-1/4:ℝ)

theorem quarter_budget {A B C t : ℝ} (ht : 0<t) (a : 0≤A) (b : 0≤B) (c : 0≤C)
    (I : Finset ℕ) :
    (∑k∈I,omega t (k+1:ℕ)*linearShape A B C (((k+1:ℕ):ℝ)/t))≤2.55*A+2.66*B+3.05*C := by
  let w:=fun k : ℕ=>omega t (k+1:ℕ)
  let s:=fun k : ℕ=>((k+1:ℕ):ℝ)/t
  have partialSum (e : ℝ) (lo : -1<e) (hi : e<1) : (∑k∈I,w k*(s k)^e)≤moment t e :=
    (moment_bound ht lo hi).1.sum_le_tsum I (fun k _=>by unfold w s omega;positivity)
  have z : (∑k∈I,w k)≤2.55 := by simpa using (partialSum 0 (by norm_num) (by norm_num)).trans (half_moments ht).1
  have p:=(partialSum (1/4) (by norm_num) (by norm_num)).trans (quarter_moments ht).1
  have m:=(partialSum (-1/4) (by norm_num) (by norm_num)).trans (quarter_moments ht).2
  change (∑k∈I,w k*linearShape A B C (s k))≤_
  simp_rw [show ∀k,w k*linearShape A B C (s k)=w k*A+(w k*(s k)^(1/4:ℝ))*B+(w k*(s k)^(-1/4:ℝ))*C by intro k;unfold linearShape;ring]
  rw [sum_add_distrib,sum_add_distrib,←sum_mul,←sum_mul,←sum_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right z a) (mul_le_mul_of_nonneg_right p b)) (mul_le_mul_of_nonneg_right m c)

/-- The individual quarter moments apply when a complete-difference bound
is supplied as a sum of three terms on the two separated coefficient sets. -/
theorem rectangle_quarter {n : ℕ} (hn : 0<n) (P D : Finset ℕ) (w c : ℕ→ℝ)
    (pp : ∀p∈P,0<p) (dd : ∀d∈D,0<d) {M L A B C : ℝ}
    (m : 0<M) (l : 0<L) (a : 0≤A) (b : 0≤B) (cc : 0≤C)
    (estimate : ∀k : ℤ,k≠0 → ∀y∈Set.Icc ((n:ℝ)^2+n-n) ((n:ℝ)^2+n+n),
      let u:=linearShape A B C (|(k:ℝ)|/(M*L/n))
      ‖rectPhase P D (fun p=>(w p:ℂ)*M/p) (fun d=>(c d:ℂ)*L/d) k y‖≤u ∧
      ‖rectPhase P D (fun p=>(w p:ℂ)*(p:ℂ)/(2*M)) (fun d=>(c d:ℂ)*(d:ℂ)/(2*L)) k y‖≤u) :
    |DyadicBlockMachine.rectangle n P D w c|≤2.55*A+2.66*B+3.05*C := by
  let f:=rectMode P D (fun p=>(w p:ℂ)) (fun d=>(c d:ℂ)) n ((n:ℝ)^2+n)
  have hp : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have single (k : ℤ) (hk : k≠0) :
      ‖f k‖≤omega (M*L/n) |(k:ℝ)| * linearShape A B C (|(k:ℝ)|/(M*L/n))/2 := by
    have pos : 0≤ |(k:ℝ)|/(M*L/n) := by positivity
    apply combine_modes hp m l (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hk)) (by unfold linearShape;positivity)
    · exact low_mode_bound hn P D _ _ pp dd hk m l (fun y hy=>(estimate k hk y hy).1)
    · rw [sq_abs];exact high_mode_bound P D _ _ m l (fun y hy=>(estimate k hk y hy).2)
  have zero : f 0=0 := by simp [f,rectMode,highMode]
  have result:=signed_sum_le (modes_sum hn P D w c pp dd) zero _ (fun N=>quarter_budget (div_pos (mul_pos m l) hp) a b cc (range N)) (fun k=>by
    have pair:=add_le_add (single (k+1:ℕ) (by positivity)) (single (-(k+1:ℕ):ℤ) (by push_cast;omega))
    simp only [Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (k+1))] at pair
    change ‖f _‖+‖f _‖≤_
    linarith only [pair])
  simpa using result

end
end LegendreP2.TentFourier
