module

public import LegendreP2.DyadicFrequencyMoments
public import LegendreP2.DyadicTentRectangle

@[expose] public section

namespace LegendreP2.TentFourier
open Finset Filter
open scoped Topology
noncomputable section

def variance (A B C s : ℝ) := A+B*s^(1/2:ℝ)+C*s^(-1/2:ℝ)

private theorem moment_partial {t e : ℝ} (ht : 0<t) (lo : -1<e) (hi : e<1) (I : Finset ℕ) :
    (∑k∈I,omega t (k+1:ℕ)*(((k+1:ℕ):ℝ)/t)^e)≤moment t e :=
  (moment_bound ht lo hi).1.sum_le_tsum I (fun k _=>by unfold omega;positivity)

/-- The joint square root is retained until after summing both frequency
signs. This gives the same three uniform constants at every aspect ratio. -/
theorem weighted_cauchy {t A B C : ℝ} (ht : 0<t) (a : 0≤A) (b : 0≤B) (c : 0≤C) (I : Finset ℕ) :
    (∑k∈I,omega t (k+1:ℕ)*Real.sqrt (variance A B C (((k+1:ℕ):ℝ)/t)))≤
      Real.sqrt (2.55*(2.55*A+3.05*B+4.256*C)) := by
  let w:=fun k : ℕ=>omega t (k+1:ℕ)
  let s:=fun k : ℕ=>((k+1:ℕ):ℝ)/t
  have wp (k : ℕ) : 0≤w k := by unfold w omega;positivity
  have sp (k : ℕ) : 0≤s k := by unfold s;positivity
  have vp (k : ℕ) : 0≤variance A B C (s k) := by unfold variance;have :=sp k;positivity
  have moments:=half_moments ht
  have z : (∑k∈I,w k)≤2.55 := by simpa [w] using (moment_partial (e:=0) ht (by norm_num) (by norm_num) I).trans moments.1
  have plus : (∑k∈I,w k*(s k)^(1/2:ℝ))≤3.05 := (moment_partial ht (by norm_num) (by norm_num) I).trans moments.2.1
  have minus : (∑k∈I,w k*(s k)^(-1/2:ℝ))≤4.256 := (moment_partial ht (by norm_num) (by norm_num) I).trans moments.2.2
  have g : (∑k∈I,w k*variance A B C (s k))≤2.55*A+3.05*B+4.256*C := by
    simp_rw [show ∀k,w k*variance A B C (s k)=w k*A+(w k*(s k)^(1/2:ℝ))*B+(w k*(s k)^(-1/2:ℝ))*C by intro k;unfold variance;ring]
    rw [sum_add_distrib,sum_add_distrib,←sum_mul,←sum_mul,←sum_mul]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right z a) (mul_le_mul_of_nonneg_right plus b)) (mul_le_mul_of_nonneg_right minus c)
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul I (r:=fun k=>w k*Real.sqrt (variance A B C (s k)))
    (fun k _=>wp k) (fun k _=>mul_nonneg (wp k) (vp k)) (fun k _=>by rw [mul_pow,Real.sq_sqrt (vp k)];nlinarith only [sq_nonneg (w k)])
  exact Real.le_sqrt_of_sq_le (cs.trans (mul_le_mul z g (sum_nonneg (fun k _=>mul_nonneg (wp k) (vp k))) (by norm_num)))

theorem signed_sum_le {f : ℤ→ℂ} {v : ℂ} (series : HasSum f v) (zero : f 0=0)
    (weight : ℕ→ℝ) {cap : ℝ} (budget : ∀N, (∑k∈range N,weight k)≤cap)
    (cell : ∀k : ℕ,‖f (k+1:ℕ)‖+‖f (-(k+1:ℕ):ℤ)‖≤weight k) : ‖v‖≤cap := by
  let g:=fun k : ℕ=>f k+f (-(k:ℤ))
  have h : HasSum g v := by simpa [g,zero] using series.nat_add_neg
  have shifted : HasSum (fun k : ℕ=>g (k+1)) v := by
    simpa [g,zero] using (hasSum_nat_add_iff' (f:=g) 1).mpr h
  apply le_of_tendsto shifted.tendsto_sum_nat.norm
  apply Eventually.of_forall
  intro N
  apply (norm_sum_le _ _).trans
  apply le_trans _ (budget N)
  exact sum_le_sum (fun k _=>(norm_add_le _ _).trans (cell k))

theorem signed_series_bound {f : ℤ→ℂ} {v : ℂ} (series : HasSum f v) (zero : f 0=0)
    {t A B C : ℝ} (ht : 0<t) (a : 0≤A) (b : 0≤B) (c : 0≤C)
    (cell : ∀k : ℕ, ‖f (k+1:ℕ)‖+‖f (-(k+1:ℕ):ℤ)‖≤
      omega t (k+1:ℕ)*Real.sqrt (variance A B C (((k+1:ℕ):ℝ)/t))) :
    ‖v‖≤Real.sqrt (2.55*(2.55*A+3.05*B+4.256*C)) := by
  exact signed_sum_le series zero _ (fun N=>weighted_cauchy ht a b c (range N)) cell

theorem combine_modes {v u n M L k : ℝ} (hp : 0<n) (m : 0<M) (l : 0<L) (kk : k≠0)
    (u0 : 0≤u) (low : v≤n/(M*L)*u) (high : v≤4*M*L/(Real.pi^2*k^2*n)*u) :
    v≤omega (M*L/n) k*u/2 := by
  have eq : omega (M*L/n) k/2=min (n/(M*L)) (4*M*L/(Real.pi^2*k^2*n)) := by
    unfold omega
    rw [show 2/(M*L/n)*min 1 (((2/Real.pi)*(M*L/n)/k)^2)/2 =
      (n/(M*L))*min 1 (((2/Real.pi)*(M*L/n)/k)^2) by field_simp]
    rw [mul_min_of_nonneg _ _ (by positivity : 0≤n/(M*L)),mul_one]
    congr 1
    field_simp;ring
  rw [show omega (M*L/n) k*u/2=(omega (M*L/n) k/2)*u by ring,eq,
    min_mul_of_nonneg _ _ u0]
  exact le_min low high

/-- Bound the actual square-window discrepancy from estimates on the two
separated exponential sums for both frequency signs. -/
theorem rectangle_bound {n : ℕ} (hn : 0<n) (P D : Finset ℕ) (w c : ℕ→ℝ)
    (pp : ∀p∈P,0<p) (dd : ∀d∈D,0<d) {M L A B C : ℝ}
    (m : 0<M) (l : 0<L) (a : 0≤A) (b : 0≤B) (cc : 0≤C)
    (estimate : ∀k : ℤ,k≠0 → ∀y∈Set.Icc ((n:ℝ)^2+n-n) ((n:ℝ)^2+n+n),
      let u:=Real.sqrt (variance A B C (|(k:ℝ)|/(M*L/n)))
      ‖rectPhase P D (fun p=>(w p:ℂ)*M/p) (fun d=>(c d:ℂ)*L/d) k y‖≤u ∧
      ‖rectPhase P D (fun p=>(w p:ℂ)*(p:ℂ)/(2*M)) (fun d=>(c d:ℂ)*(d:ℂ)/(2*L)) k y‖≤u) :
    |DyadicBlockMachine.rectangle n P D w c|≤Real.sqrt (2.55*(2.55*A+3.05*B+4.256*C)) := by
  let f:=rectMode P D (fun p=>(w p:ℂ)) (fun d=>(c d:ℂ)) n ((n:ℝ)^2+n)
  have hp : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have single (k : ℤ) (hk : k≠0) :
      ‖f k‖≤omega (M*L/n) |(k:ℝ)| * Real.sqrt (variance A B C (|(k:ℝ)|/(M*L/n)))/2 := by
    apply combine_modes hp m l (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hk)) (Real.sqrt_nonneg _)
    · exact low_mode_bound hn P D _ _ pp dd hk m l (fun y hy=>(estimate k hk y hy).1)
    · rw [sq_abs];exact high_mode_bound P D _ _ m l (fun y hy=>(estimate k hk y hy).2)
  have zero : f 0=0 := by simp [f,rectMode,highMode]
  have cells (k : ℕ) := add_le_add (single (k+1:ℕ) (by positivity)) (single (-(k+1:ℕ):ℤ) (by push_cast;omega))
  have result:=signed_series_bound (modes_sum hn P D w c pp dd) zero (div_pos (mul_pos m l) hp) a b cc (fun k=>by
    have pair:=cells k
    simp only [Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (k+1))] at pair
    change ‖f _‖+‖f _‖≤_
    linarith only [pair])
  simpa using result

end
end LegendreP2.TentFourier
