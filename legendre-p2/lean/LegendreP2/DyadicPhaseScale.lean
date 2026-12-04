module

public import LegendreP2.DyadicFrequencyBalance

@[expose] public section

namespace LegendreP2.TentFourier
open Finset Real
noncomputable section

def windowScale (n : ℕ) := Real.sqrt (n^2+2*n:ℕ)

theorem endpoint_ratio {n : ℕ} (big : 200≤n) {y : ℝ}
    (hy : y∈Set.Icc ((n:ℝ)^2+n-n) ((n:ℝ)^2+n+n)) :
    windowScale n/2≤y/n ∧ y/n≤windowScale n/0.99 := by
  have nb : (200:ℝ)≤n := by exact_mod_cast big
  have np : (0:ℝ)<n := by linarith
  have sp:=Real.sqrt_nonneg ((n^2+2*n:ℕ):ℝ)
  have sq:=Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (n^2+2*n))
  change 0≤windowScale n at sp
  change windowScale n^2=((n^2+2*n:ℕ):ℝ) at sq
  push_cast at sq
  have s0 : (n:ℝ)≤windowScale n := by nlinarith
  have s2 : windowScale n≤n+1 := by nlinarith
  have left : (n:ℝ)≤y/n := (le_div_iff₀ np).mpr (by linarith only [hy.1])
  have right : y/n≤n+2 := (div_le_iff₀ np).mpr (by linarith only [hy.2])
  refine ⟨by linarith only [s2,left,nb],right.trans ((le_div_iff₀ (by norm_num)).mpr ?_)⟩
  linarith only [s0,nb]

private theorem freq_factors {s S f : ℝ} (sp : 0<s) (hS : 0<S)
    (lo : s*S/2≤f) (hi : f≤s*S/0.99) :
    √f ≤ 1.006*√S*s^(1/2:ℝ) ∧ 1/√f≤1.41422/√S*s^(-1/2:ℝ) := by
  have cap : √(1/0.99:ℝ)≤1.006 := by
    apply Real.sqrt_le_iff.mpr;norm_num
  have two : √(2:ℝ)≤1.41422 := by apply Real.sqrt_le_iff.mpr;norm_num
  have z : 0<√f := Real.sqrt_pos.mpr ((by positivity : 0<s*S/2).trans_le lo)
  have v := Real.sqrt_le_sqrt hi
  rw [show s*S/0.99=(s*S)*(1/0.99) by ring,Real.sqrt_mul (mul_pos sp hS).le,Real.sqrt_mul sp.le] at v
  have u:=Real.sqrt_le_sqrt lo
  rw [Real.sqrt_div (mul_pos sp hS).le,Real.sqrt_mul sp.le] at u
  have p0 := Real.sqrt_pos.mpr sp
  have s0 := Real.sqrt_pos.mpr hS
  rw [←Real.sqrt_eq_rpow,show (-1/2:ℝ)= -(1/2) by ring,Real.rpow_neg sp.le,←Real.sqrt_eq_rpow]
  constructor
  · exact v.trans ((mul_le_mul_of_nonneg_left cap (mul_pos p0 s0).le).trans_eq (by ring))
  · rw [div_le_iff₀ (by positivity : 0<√(2:ℝ))] at u
    rw [one_div,inv_le_iff_one_le_mul₀ z]
    field_simp [p0.ne',s0.ne']
    nlinarith only [u,mul_le_mul_of_nonneg_left two z.le]

theorem unitCoeffs (u : ℕ→ℝ) (T : Finset ℕ) {N : ℝ} (np : 0<N)
    (axis : ∀p∈T,N≤p ∧ (p:ℝ)≤2*N) (bound : ∀p∈T,|u p|≤1) :
    (∀p∈T,‖(u p:ℂ)*N/p‖≤1) ∧ (∀p∈T,‖(u p:ℂ)*(p:ℂ)/(2*N)‖≤1) := by
  constructor <;> intro p hp
  · rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos np,div_le_one (np.trans_le (axis p hp).1)]
    exact (mul_le_of_le_one_left np.le (bound p hp)).trans (axis p hp).1
  · simp only [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_ofNat,abs_of_pos np]
    rw [div_le_one (by positivity)]
    exact (mul_le_of_le_one_left (Nat.cast_nonneg p) (bound p hp)).trans (axis p hp).2

/-- A correlation bound on either pair of separated weights can now be
applied on the whole physical square. The frequency parameter is the
absolute frequency times the actual phase endpoint divided by the
product of the two box lengths. -/
theorem from_correlation {n : ℕ} (big : 200≤n) (P D : Finset ℕ) (w c : ℕ→ℝ)
    {M L A B C : ℝ} (m : 0<M) (l : 0<L)
    (ps : ∀p∈P,M≤p ∧ (p:ℝ)≤2*M) (ds : ∀d∈D,L≤d ∧ (d:ℝ)≤2*L)
    (wp : ∀p∈P,|w p|≤1) (dc : ∀d∈D,|c d|≤1) (a : 0≤A) (b : 0≤B) (cc : 0≤C)
    (corr : ∀(u v : ℕ→ℂ), (∀p∈P,‖u p‖≤1) → (∀d∈D,‖v d‖≤1) →
      ∀k : ℤ,k≠0 → ∀y∈Set.Icc ((n:ℝ)^2+n-n) ((n:ℝ)^2+n+n),
      let F:=|(k:ℝ)| * y/(M*L)
      ‖rectPhase P D u v k y‖^2≤A+B*√F+C/√F) :
    |DyadicBlockMachine.rectangle n P D w c|≤
      √(2.55*(2.55*A+3.05*(B*(1.006*√(windowScale n)))+4.256*(C*(1.41422/√(windowScale n))))) := by
  have hn : 0<n := by omega
  have hn' := Nat.cast_pos (α:=ℝ).mpr hn
  have hS : 0<windowScale n := by unfold windowScale;positivity
  have u:=unitCoeffs w P m ps wp
  have v:=unitCoeffs c D l ds dc
  apply rectangle_bound hn P D w c (fun p hp=>Nat.cast_pos.mp (m.trans_le (ps p hp).1))
    (fun d hd=>Nat.cast_pos.mp (l.trans_le (ds d hd).1)) m l a (by positivity) (by positivity)
  intro k hk y hy
  let s:=|(k:ℝ)|/(M*L/n)
  let F:=|(k:ℝ)| * y/(M*L)
  have sp : 0<s := div_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hk)) (div_pos (mul_pos m l) hn')
  have ratio:=endpoint_ratio big hy
  have eqf : F=s*(y/n) := by unfold F s;field_simp
  have f:=freq_factors sp hS (f:=F) (by
    rw [eqf,mul_div_assoc];exact mul_le_mul_of_nonneg_left ratio.1 sp.le) (by
    rw [eqf,mul_div_assoc];exact mul_le_mul_of_nonneg_left ratio.2 sp.le)
  have major : A+B*√F+C/√F≤variance A (B*(1.006*√(windowScale n))) (C*(1.41422/√(windowScale n))) s := by
    calc
      _ = A+B*√F+C*(1/√F) := by ring
      _ ≤ A+B*(1.006*√(windowScale n)*s^(1/2:ℝ))+C*(1.41422/√(windowScale n)*s^(-1/2:ℝ)) :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left f.1 b)) (mul_le_mul_of_nonneg_left f.2 cc)
      _ = _ := by unfold variance;ring
  exact ⟨Real.le_sqrt_of_sq_le ((corr _ _ u.1 v.1 k hk y hy).trans major),
    Real.le_sqrt_of_sq_le ((corr _ _ u.2 v.2 k hk y hy).trans major)⟩

end
end LegendreP2.TentFourier
