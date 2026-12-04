module

public import LegendreP2.DyadicFourthMoments
public import LegendreP2.DyadicPhaseScale

@[expose] public section

namespace LegendreP2.TentFourier
open Finset Real
noncomputable section

def fourth (u : ℝ) := √(√u)
theorem fourth_rpow {u : ℝ} (hu : 0≤u) : fourth u=u^(1/4:ℝ) := by
  unfold fourth
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul hu];norm_num

private theorem fourth_phase {s S F : ℝ} (p : 0<s) (h : 0<S)
    (lo : s*S/2≤F) (hi : F≤s*S/0.99) :
    fourth F≤1.01*fourth S*s^(1/4:ℝ) ∧
    1/fourth F≤1.2/fourth S*s^(-1/4:ℝ) := by
  have r : 0<F := (by positivity : 0<s*S/2).trans_le lo
  have pos (x : ℝ) (xp : 0<x) : 0<fourth x := sqrt_pos.mpr (sqrt_pos.mpr xp)
  have mult (x y : ℝ) (hx : 0≤x) : fourth (x*y)=fourth x*fourth y := by
    simp only [fourth,sqrt_mul hx,sqrt_mul (sqrt_nonneg x)]
  have divi (x y : ℝ) (hx : 0≤x) : fourth (x/y)=fourth x/fourth y := by
    simp only [fourth,sqrt_div hx,sqrt_div (sqrt_nonneg x)]
  have upper:=sqrt_le_sqrt (sqrt_le_sqrt hi)
  change fourth F≤fourth (s*S/0.99) at upper
  rw [show s*S/0.99=s*S*(1/0.99) by ring,mult _ _ (mul_nonneg p.le h.le),mult _ _ p.le] at upper
  have cap : fourth (1/0.99)≤1.01 := by
    unfold fourth;apply sqrt_le_iff.mpr;constructor
    · norm_num
    · apply sqrt_le_iff.mpr;norm_num
  have lower:=sqrt_le_sqrt (sqrt_le_sqrt lo)
  change fourth (s*S/2)≤fourth F at lower
  rw [divi _ _ (mul_nonneg p.le h.le),mult _ _ p.le,div_le_iff₀ (pos 2 (by norm_num))] at lower
  have two : fourth 2≤1.2 := by
    unfold fourth;apply sqrt_le_iff.mpr;constructor
    · norm_num
    · apply sqrt_le_iff.mpr;norm_num
  rw [show (-1/4:ℝ)= -(1/4) by ring,Real.rpow_neg p.le,←fourth_rpow p.le]
  constructor
  · exact upper.trans ((mul_le_mul_of_nonneg_left cap (mul_nonneg (pos s p).le (pos S h).le)).trans_eq (by ring))
  · rw [one_div,inv_le_iff_one_le_mul₀ (pos F r)]
    field_simp [(pos s p).ne',(pos S h).ne']
    apply (le_div_iff₀ (mul_pos (pos S h) (pos s p))).mpr
    nlinarith only [lower,mul_le_mul_of_nonneg_left two (pos F r).le]

/-- Read a complete-difference bound at every actual phase
endpoint. The quarter moments retain the short-axis support factors. -/
theorem from_complete {n : ℕ} (big : 200≤n) (P D : Finset ℕ) (w c : ℕ→ℝ)
    {M L A B C : ℝ} (m : 0<M) (l : 0<L)
    (ps : ∀p∈P,M≤p ∧ (p:ℝ)≤2*M) (ds : ∀d∈D,L≤d ∧ (d:ℝ)≤2*L)
    (wp : ∀p∈P,|w p|≤1) (dc : ∀d∈D,|c d|≤1) (a : 0≤A) (b : 0≤B) (cc : 0≤C)
    (corr : ∀(u v : ℕ→ℂ), (∀p∈P,‖u p‖≤1) → (∀d∈D,‖v d‖≤1) →
      ∀k : ℤ,k≠0 → ∀y∈Set.Icc ((n:ℝ)^2+n-n) ((n:ℝ)^2+n+n),
      let F:=|(k:ℝ)| * y/(M*L)
      ‖rectPhase P D u v k y‖≤A+B*fourth F+C/fourth F) :
    |DyadicBlockMachine.rectangle n P D w c|≤
      2.55*A+2.66*(B*(1.01*fourth (windowScale n)))+3.05*(C*(1.2/fourth (windowScale n))) := by
  have hn : 0<n := by omega
  have hn' := Nat.cast_pos (α:=ℝ).mpr hn
  have hS : 0<windowScale n := by unfold windowScale;positivity
  have hq : 0<fourth (windowScale n) := sqrt_pos.mpr (sqrt_pos.mpr hS)
  have u:=unitCoeffs w P m ps wp
  have v:=unitCoeffs c D l ds dc
  apply rectangle_quarter hn P D w c (fun p hp=>Nat.cast_pos.mp (m.trans_le (ps p hp).1))
    (fun d hd=>Nat.cast_pos.mp (l.trans_le (ds d hd).1)) m l a (by positivity) (by positivity)
  intro k hk y hy
  let s:=|(k:ℝ)|/(M*L/n)
  let F:=|(k:ℝ)| * y/(M*L)
  have sp : 0<s := div_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hk)) (div_pos (mul_pos m l) hn')
  have ratio:=endpoint_ratio big hy
  have eqf : F=s*(y/n) := by unfold F s;field_simp
  have lo : s*windowScale n/2≤F := by rw [eqf,mul_div_assoc];exact mul_le_mul_of_nonneg_left ratio.1 sp.le
  have hi : F≤s*windowScale n/0.99 := by rw [eqf,mul_div_assoc];exact mul_le_mul_of_nonneg_left ratio.2 sp.le
  have factors:=fourth_phase sp hS lo hi
  have major : A+B*fourth F+C/fourth F ≤ linearShape A (B*(1.01*fourth (windowScale n))) (C*(1.2/fourth (windowScale n))) s := by
    calc
      _ = A+B*fourth F+C*(1/fourth F) := by ring
      _ ≤ A+B*(_ * _)+C*(_ * _) := add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left factors.1 b)) (mul_le_mul_of_nonneg_left factors.2 cc)
      _ = _ := by unfold linearShape;ring
  exact ⟨(corr _ _ u.1 v.1 k hk y hy).trans major,
    (corr _ _ u.2 v.2 k hk y hy).trans major⟩

end
end LegendreP2.TentFourier
