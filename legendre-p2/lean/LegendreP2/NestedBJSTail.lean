module

public import LegendreP2.NestedBJS
public import LegendreP2.NestedRepairedModel
public import LegendreP2.NestedCountConclusion

@[expose] public section

namespace LegendreP2.NestedBJS
open Finset NestedFirstFailure NestedAssembly NestedConclusion NestedModel NestedQuadrature
noncomputable section

private theorem prime_range (n : ℕ) (p : ℕ) (h : p∈ordinary n) : p.Prime ∧ Real.exp 15≤(p:ℝ) ∧ (p:ℝ)<z n := by
  obtain ⟨s,lo⟩ := mem_filter.mp ((mem_sort ..).mp h)
  obtain ⟨lt,pr⟩ := Nat.mem_primesBelow.mp s
  exact ⟨pr,lo,Nat.lt_ceil.mp lt⟩

private theorem mean_eq (n p : ℕ) (b : Bool) : largeMean n p b=mass (level n p) (ordinary n) b/density t (ordinary n) := by
  have nd : (ordinary n).Nodup := Finset.sort_nodup ..
  rw [density,←List.prod_toFinset _ nd]; rfl

private theorem parameters {n : ℕ} (hn : 2≤n) (hl : 8900≤L n) :
    0<X n ∧ 2≤z n ∧ Real.log (z n)=(u:ℝ)*L n ∧ Real.log (y n)=(v:ℝ)*L n := by
  have nu : (2:ℝ)≤n := by exact_mod_cast hn
  refine ⟨by unfold X; push_cast; nlinarith,?_,Real.log_exp _,Real.log_exp _⟩
  apply le_trans _ (Real.add_one_le_exp _)
  norm_num [u]; linarith

theorem base_bounds_with {C co ce : ℝ} (hd : Cutpoints.Dusart56 C) (hco : 0≤co)
    (up : UpperMassBound co) (low : LowerMassBound ce)
    {n : ℕ} (hn : 2≤n) (hl : 8900≤L n) :
    repairedLower ce ≤ largeMean n 1 false ∧ largeMean n 1 true ≤ c₀/3+co*0.00012 := by
  have ⟨hx,hz,zlog,_⟩ := parameters hn hl
  have dp : 0<level n 1 := by simp [level,Real.rpow_pos_of_pos hx]
  have lg : Real.log (level n 1)=(G:ℝ)*L n := by
    rw [level,if_pos rfl,Real.log_rpow hx]; norm_num [NestedGeometry.G,G]; rfl
  have dom : Domain (ordinary n) (z n) (level n 1) := domain_of_dusart hd (Finset.sortedGT_sort _).pairwise (prime_range n) hz
    ((Real.log_le_log_iff (by linarith : 0<z n) dp).mp (by rw [zlog,lg]; norm_num [u,G]; linarith))
  have s : Real.log (level n 1)/Real.log (z n)=s₀ := by rw [lg,zlog]; norm_num [s₀,G,u]; field_simp; ring
  have s2 : (2:ℝ)≤s₀ := by norm_num [s₀]
  have h₁ := low dom (s ▸ s2)
  have h₂ := up dom
  dsimp only at h₁ h₂
  rw [s] at h₁ h₂
  rw [mean_eq,mean_eq]
  have damp : damping s₀=(3/s₀)*Real.exp (2-s₀) := by
    unfold damping; rw [min_eq_right (by norm_num [s₀]),max_eq_right (by norm_num [s₀]),neg_sub]
  have one : damping s₀≤1 := by
    rw [damp]; apply mul_le_one₀ (by norm_num [s₀]) (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by norm_num [s₀]))
  refine ⟨?_,?_⟩
  · unfold repairedLower; unfold lowerFunction at h₁; rw [damp] at h₁; linarith only [h₁]
  · rw [upperFunction,if_pos (by norm_num [s₀])] at h₂
    have sc := mul_le_mul_of_nonneg_left one (mul_nonneg (by norm_num : (0:ℝ)≤0.00012) hco)
    linarith only [h₂,sc]

theorem marked_bounds_with {C co : ℝ} (hd : Cutpoints.Dusart56 C) (hco : 0≤co) (up : UpperMassBound co)
    {n : ℕ} (hn : 2≤n) (hl : 8900≤L n) {p : ℕ} (hp : p∈marked n) :
    let x:=Real.log p/L n
    Richert.unitCharge (y n) p*largeMean n p true ≤ 1.000001*(c₀*qWeight x+0.00012*co*wWeight x) := by
  have ⟨hx,hz,zlog,ylog⟩ := parameters hn hl
  obtain ⟨hp',lo⟩ := mem_filter.mp hp
  obtain ⟨lt,pr⟩ := Nat.mem_primesBelow.mp hp'
  have hi : (p:ℝ)<y n := Nat.lt_ceil.mp lt
  have pp : (0:ℝ)<p := by exact_mod_cast pr.pos
  have Lp : 0<L n := by linarith
  let x := Real.log p/L n
  have ux : (u:ℝ)≤x := (le_div_iff₀ Lp).mpr (zlog.symm ▸ (Real.log_le_log (by linarith) lo))
  have xv : x≤(v:ℝ) := (div_le_iff₀ Lp).mpr (ylog ▸ (Real.log_lt_log pp hi).le)
  have eqp : x*L n=Real.log p := div_mul_cancel₀ _ Lp.ne'
  let rate := min (G:ℝ) (2*(beta:ℝ)-x)-x
  have lg : Real.log (level n p)=rate * L n := by
    rw [level,if_neg pr.ne_one,Real.log_div (Real.rpow_pos_of_pos hx _).ne' pp.ne',Real.log_rpow hx]
    change min (0.55:ℝ) (2*(14/29)-x)*L n-Real.log p = _
    rw [←eqp]; dsimp [rate]; norm_num [G,beta]; ring
  have rlow : 0.0147≤rate := by
    apply le_sub_iff_add_le.mpr
    apply le_min <;> norm_num [v,b,G,beta] at xv ⊢ <;> linarith
  have e130 : Real.exp 130≤level n p := (Real.le_log_iff_exp_le (by
    rw [level,if_neg pr.ne_one]; positivity)).mp (by rw [lg]; nlinarith only [mul_le_mul rlow hl (by norm_num) (by linarith)])
  have rr : Real.log (level n p)/Real.log (z n)=R x := by
    rw [lg,zlog]; unfold R; dsimp [rate]; field_simp [Lp.ne']
  have rcap : R x≤3.5 := by
    apply (div_le_iff₀ (by norm_num [u] : 0<(u:ℝ))).mpr
    apply (sub_le_sub_right (min_le_left (G:ℝ) (2*(beta:ℝ)-x)) x).trans
    norm_num [u,G] at ux ⊢; linarith
  have bound := clipped_upper_with hd hco up (Finset.sortedGT_sort _).pairwise (prime_range n) hz e130 (rr ▸ rcap)
  rw [rr] at bound
  have pos : 0≤1-(b:ℝ)*x := by
    have scale : (b:ℝ)*v=1 := by norm_num [b,v]
    linarith only [mul_le_mul_of_nonneg_left xv (by norm_num [b] : 0≤(b:ℝ)),scale]
  have unit : Richert.unitCharge (y n) p=1-(b:ℝ)*x := by
    unfold Richert.unitCharge; rw [ylog,←eqp]
    have rat : x*L n/((v:ℝ)*L n)=(b:ℝ)*x := by norm_num [b,v]; field_simp
    rw [rat,max_eq_right pos]
  dsimp only
  change Richert.unitCharge (y n) p * largeMean n p true ≤ 1.000001*(c₀*qWeight x+0.00012*co*wWeight x)
  rw [unit,mean_eq]
  apply (mul_le_mul_of_nonneg_left bound pos).trans_eq
  unfold damping qWeight wWeight; ring

private theorem base_bounds {C : ℝ} (hd : Cutpoints.Dusart56 C) (analytic : Proposition13Estimates)
    {n : ℕ} (hn : 2≤n) (hl : 8900≤L n) :
    lowerModel ≤ largeMean n 1 false ∧ largeMean n 1 true ≤ c₀/3+109*0.00012 :=
  base_bounds_with hd (co:=109) (ce:=110) (by norm_num) (fun dom => mass_upper analytic dom)
    (fun dom hs => mass_lower analytic dom hs) hn hl

private theorem marked_bounds {C : ℝ} (hd : Cutpoints.Dusart56 C) (analytic : Proposition13Estimates)
    {n : ℕ} (hn : 2≤n) (hl : 8900≤L n) {p : ℕ} (hp : p∈marked n) :
    let x:=Real.log p/L n
    Richert.unitCharge (y n) p*largeMean n p true ≤ 1.000001*(c₀*qWeight x+0.00012*109*wWeight x) :=
  marked_bounds_with hd (co:=109) (by norm_num) (fun dom => mass_upper analytic dom) hn hl hp

/-- Infinite part conditional on Dusart's reciprocal-prime estimate and the
explicit upper/lower sieve inequalities with the factors as printed in BJS.
See NestedTau for the audit of their published numerical derivation. All presieve means, counts and physical remainders are discharged. -/
theorem inSquare_of_published_estimates {C : ℝ} (hd : Cutpoints.Dusart56 C) (analytic : Proposition13Estimates)
    {n : ℕ} (hn : 2≤n) (hl : 8900≤L n) : InSquare n := by
  obtain ⟨slo,shi⟩ := certified_small_means hl
  obtain ⟨lo,hi⟩ := base_bounds hd analytic hn hl
  apply inSquare_of_main hd hn hl (main_of_sieve_bounds hd hl slo.le shi.le lo hi _)
  exact fun _ h => marked_bounds hd analytic hn hl h

end
end LegendreP2.NestedBJS
