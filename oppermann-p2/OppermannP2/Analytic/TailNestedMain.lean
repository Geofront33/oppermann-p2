/-
Adapted from the Apache-2.0 LegendreP2 files NestedQuadrature,
NestedBJS, NestedBJSTail, NestedRepairedModel, NestedRepairedBJS,
and NestedTailFromDusart.
-/
import LegendreP2.NestedTailFromDusart
import OppermannP2.Analytic.ExplicitPrimeEstimates

/-!
Check with the Legendre build prefix first on `LEAN_PATH`. The auxiliary
lemmas below refer to the arithmetic and geometric facts in the compiled
Legendre modules. The prime estimates are supplied by the Oppermann proof.
-/

namespace OppermannP2.TailNestedMain

open LegendreP2

noncomputable section

open Lean Elab Term in
/-- Read a specific auxiliary declaration from the compiled upstream module. -/
elab "legendrePrivate% " moduleName:ident ns:ident leaf:ident : term => do
  let internal := Name.num (Name.mkSimple "_private" ++ moduleName.getId) 0
  let name := internal ++ ns.getId ++ leaf.getId
  let _ ← getConstInfo name
  return mkConst name

namespace Quadrature
open Finset NestedModel NestedQuadrature

private abbrev coords := legendrePrivate% LegendreP2.NestedQuadrature LegendreP2.NestedQuadrature coords
private abbrev shape := legendrePrivate% LegendreP2.NestedQuadrature LegendreP2.NestedQuadrature shape
private abbrev weights := legendrePrivate% LegendreP2.NestedQuadrature LegendreP2.NestedQuadrature weights
private abbrev r_antitone := legendrePrivate% LegendreP2.NestedQuadrature LegendreP2.NestedQuadrature r_antitone
private abbrev real_terms := legendrePrivate% LegendreP2.NestedQuadrature LegendreP2.NestedQuadrature real_terms
private abbrev covers := legendrePrivate% LegendreP2.NestedQuadrature LegendreP2.NestedQuadrature covers

private def maxW (k : ℕ) : ℝ :=
  (1-(b:ℝ)*left k)*min 1 (3/R (right k))*(damping (r (right k)):ℝ)/min 1 (R (right k))
private def mass (k : ℕ) : ℝ := (width k:ℝ)/(left k)+5/(((left k:ℝ)*8900)^3)

private theorem bin {L : ℝ} (theta : DyadicPrimeMass.Theta4) (hL : 8900 ≤ L)
    {k : ℕ} (hk : k < 2048) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ Real.exp ((left k:ℝ)*L) ≤ p ∧ (p:ℝ) ≤ Real.exp ((right k:ℝ)*L)) :
    (∑ p ∈ P,(p:ℝ)⁻¹*qWeight (Real.log p/L)) ≤ ((terms k).1:ℝ) ∧
    (∑ p ∈ P,(p:ℝ)⁻¹*wWeight (Real.log p/L)) ≤ ((terms k).2:ℝ) := by
  obtain ⟨hu,hj,hv,side⟩ := coords ⟨k,hk⟩
  have iu : (u:ℝ) ≤ left k := by exact_mod_cast hu
  have ij : (left k:ℝ) ≤ right k := by exact_mod_cast hj
  have ip : 0 < (left k:ℝ) := (by norm_num [u] : (0:ℝ)<u).trans_le iu
  have lp : 0 < L := by linarith
  have il := mul_le_mul iu hL (by norm_num : (0:ℝ)≤8900) ip.le
  have m := ExplicitPrimeEstimates.prime_bin theta P lp ip ij (by norm_num [u] at il; linarith) hp
  have fp := mul_le_mul_of_nonneg_left hL ip.le
  have small := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤5)
    (pow_pos (mul_pos ip (by norm_num : (0:ℝ)<8900)) 3) (pow_le_pow_left₀ (by positivity) fp 3)
  have mb : (∑ p ∈ P,(p:ℝ)⁻¹) ≤ mass k := by
    apply m.trans
    dsimp [mass,right]
    push_cast
    simpa only [add_sub_cancel_left] using add_le_add (le_refl ((width k:ℝ)/(left k))) small
  have point (p : ℕ) (h : p∈P) := by
    have pos : (0:ℝ)<p := by exact_mod_cast (hp p h).1.pos
    exact weights hk ((le_div_iff₀ lp).mpr ((Real.le_log_iff_exp_le pos).mpr (hp p h).2.1))
      ((div_le_iff₀ lp).mpr ((Real.log_le_iff_le_exp pos).mpr (hp p h).2.2))
  obtain ⟨rp,nn,_⟩ := shape iu (le_refl _) ij (by exact_mod_cast hv) (by exact_mod_cast side)
  have Ri := rp.trans_le (r_antitone ij)
  have qpos : 0 ≤ qWeight (left k) := by unfold qWeight; positivity
  have dpos := (Real.exp_pos _).le.trans (damping_upper (r (right k)))
  have wpos : 0 ≤ maxW k := by
    dsimp [maxW]
    exact div_nonneg (mul_nonneg (mul_nonneg nn (le_min (by norm_num) (by positivity))) dpos)
      (le_min (by norm_num) rp.le)
  rw [(real_terms k).1,(real_terms k).2]
  constructor
  · calc
      _ ≤ ∑ p ∈ P,(p:ℝ)⁻¹*qWeight (left k) := Finset.sum_le_sum (fun p h =>
        mul_le_mul_of_nonneg_left (point p h).1 (by positivity))
      _ = _ := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right mb qpos
  · calc
      _ ≤ ∑ p ∈ P,(p:ℝ)⁻¹*maxW k := Finset.sum_le_sum (fun p h =>
        mul_le_mul_of_nonneg_left (point p h).2 (by positivity))
      _ = _ := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right mb wpos

/-- Both 1024-cell meshes bound the actual marked-prime sums at their real weights. -/
theorem prime_sums {L : ℝ} (theta : DyadicPrimeMass.Theta4) (hL : 8900 ≤ L) (P : ℕ → Finset ℕ)
    (hp : ∀ k < 2048, ∀ p ∈ P k, p.Prime ∧ Real.exp ((left k:ℝ)*L) ≤ p ∧
      (p:ℝ) ≤ Real.exp ((right k:ℝ)*L)) :
    (∑ k ∈ range 2048, ∑ p ∈ P k,(p:ℝ)⁻¹*qWeight (Real.log p/L)) < 0.246150 ∧
    (∑ k ∈ range 2048, ∑ p ∈ P k,(p:ℝ)⁻¹*wWeight (Real.log p/L)) < 0.316605 := by
  have f (k : ℕ) (hk : k∈range 2048) := bin theta hL (mem_range.mp hk) (P k) (hp k (mem_range.mp hk))
  constructor
  · apply (sum_le_sum (fun k hk => (f k hk).1)).trans_lt
    rw [← Rat.cast_sum]
    exact (Rat.cast_lt.mpr model_sums.1).trans_le (by norm_num : ((0.246150:ℚ):ℝ) ≤ 0.246150)
  · apply (sum_le_sum (fun k hk => (f k hk).2)).trans_lt
    rw [← Rat.cast_sum]
    exact (Rat.cast_lt.mpr model_sums.2).trans_le (by norm_num : ((0.316605:ℚ):ℝ) ≤ 0.316605)

/-- On the entire marked-prime interval, each prime is allocated to one cell,
including the common boundary of the two meshes. -/
theorem full_prime_sums {L : ℝ} (theta : DyadicPrimeMass.Theta4) (hL : 8900 ≤ L) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ Real.exp ((u:ℝ)*L) ≤ p ∧ (p:ℝ) ≤ Real.exp ((v:ℝ)*L)) :
    (∑ p ∈ P,(p:ℝ)⁻¹*qWeight (Real.log p/L)) < 0.246150 ∧
    (∑ p ∈ P,(p:ℝ)⁻¹*wWeight (Real.log p/L)) < 0.316605 := by
  classical
  have lp : 0<L := by linarith
  have cell (p : ℕ) (h : p∈P) : ∃ k : ℕ, k<2048 ∧ Real.exp ((left k:ℝ)*L) ≤ p ∧
      (p:ℝ) ≤ Real.exp ((right k:ℝ)*L) := by
    have pos : (0:ℝ)<p := by exact_mod_cast (hp p h).1.pos
    obtain ⟨k,bnd,lo,hi⟩ := covers ((le_div_iff₀ lp).mpr ((Real.le_log_iff_exp_le pos).mpr (hp p h).2.1))
      ((div_le_iff₀ lp).mpr ((Real.log_le_iff_le_exp pos).mpr (hp p h).2.2))
    exact ⟨k,bnd,(Real.le_log_iff_exp_le pos).mp ((le_div_iff₀ lp).mp lo),
      (Real.log_le_iff_le_exp pos).mp ((div_le_iff₀ lp).mp hi)⟩
  let assign (p : ℕ) := if h : p∈P then (cell p h).choose else 0
  have spec (p : ℕ) (h : p∈P) : assign p<2048 ∧ Real.exp ((left (assign p):ℝ)*L) ≤ p ∧
      (p:ℝ) ≤ Real.exp ((right (assign p):ℝ)*L) := by
    simpa only [assign,dite_eq_left h] using (cell p h).choose_spec
  have h := prime_sums theta hL (fun k => P.filter (fun p => assign p=k)) (by
    intro k _ p h
    obtain ⟨hm,rfl⟩ := mem_filter.mp h
    exact ⟨(hp p hm).1,(spec p hm).2⟩)
  have maps : ∀ p ∈ P, assign p ∈ range 2048 := fun p h => mem_range.mpr (spec p h).1
  simpa only [Finset.sum_fiberwise_of_maps_to maps] using h

end Quadrature

open ExplicitPrimeEstimates (BJSProductRatio bjsProductRatio_of_root)

namespace Sieve
open Finset Real NestedBJS NestedFirstFailure NestedAssembly NestedConclusion
open scoped Classical

private abbrev positive_density := legendrePrivate% LegendreP2.NestedBJS LegendreP2.NestedBJS positive_density

theorem domain_of_ratio (ratio : BJSProductRatio)
    {ps : List ℕ} (ord : ps.Pairwise (· > ·)) {z D : ℝ}
    (p_ok : ∀ p∈ps, p.Prime ∧ exp 15 ≤ (p:ℝ) ∧ (p:ℝ)<z)
    (hz : 2≤z) (hD : z≤D) : Domain ps z D := by
  refine ⟨ord, fun p h => ⟨(p_ok p h).1,(p_ok p h).2.2⟩, hz, hD, ?_⟩
  intro a b ha hab _
  let P := ps.toFinset.filter (fun p : ℕ => a≤(p:ℝ) ∧ (p:ℝ)<b)
  change (BlockSieve.V P)⁻¹ ≤ _
  have ap := log_pos ha
  have bp := log_pos (ha.trans hab)
  by_cases hb : exp 15 ≤ b
  · have h := ratio P (a:=max a (exp 15))
      (le_max_right ..) (max_le hab.le hb) (fun p hp => by
        obtain ⟨member, lower, upper⟩ := mem_filter.mp hp
        obtain ⟨prime, start, _⟩ := p_ok p (List.mem_toFinset.mp member)
        exact ⟨prime, max_le lower start, upper.le⟩)
    refine h.trans ((div_le_div_of_nonneg_left (by positivity) ap
      (log_le_log (by linarith) (le_max_left ..))).trans ?_)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) bp.le) ap.le
  · have empty : P = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp => by
      obtain ⟨member, _, upper⟩ := mem_filter.mp hp
      exact hb ((p_ok p (List.mem_toFinset.mp member)).2.1.trans upper.le))
    rw [empty, BlockSieve.V, prod_empty, inv_one, le_div_iff₀ ap, one_mul]
    linarith only [log_lt_log (by linarith) hab, bp]

theorem domain_of_theta (theta : DyadicPrimeMass.Theta4) (root : ExplicitPrimeEstimates.ThetaRoot)
    {ps : List ℕ} (ord : ps.Pairwise (· > ·)) {z D : ℝ}
    (p_ok : ∀ p∈ps, p.Prime ∧ exp 15 ≤ (p:ℝ) ∧ (p:ℝ)<z)
    (hz : 2≤z) (hD : z≤D) : Domain ps z D :=
  domain_of_ratio (bjsProductRatio_of_root theta root) ord p_ok hz hD

/-- The upper bound for either order of z and D. For levels below z, the
cubic support is unchanged by truncation and the missing Euler factors cost
at most 1.000001 times log z/log D. -/
theorem clipped_upper_with_ratio {co : ℝ} (theta : DyadicPrimeMass.Theta4) (ratio : BJSProductRatio) (hco : 0≤co) (analytic : UpperMassBound co)
    {ps : List ℕ} {z D : ℝ} (ord : ps.Pairwise (· > ·))
    (p_ok : ∀ p∈ps, p.Prime ∧ Real.exp 15≤(p:ℝ) ∧ (p:ℝ)<z)
    (hz : 2≤z) (hD : Real.exp 130 ≤ D) (hr : Real.log D/Real.log z≤3.5) :
    let r := Real.log D/Real.log z
    mass D ps true/density t ps ≤ 1.000001*(c₀*(1+max 0 (r-3)^2/4)/r + 0.00012*co*damping r/min 1 r) := by
  dsimp only
  let r := Real.log D/Real.log z
  have d2 : 2≤D := by linarith only [hD,Real.add_one_le_exp (130:ℝ)]
  have lp := Real.log_pos (show 1<z by linarith)
  have ld := Real.log_pos (show 1<D by linarith)
  have rp : 0<r := div_pos ld lp
  have cpos : 0<c₀ := by unfold c₀; positivity
  by_cases full : z≤D
  · have dom := domain_of_ratio ratio ord p_ok hz full
    have r1 : 1≤r := (one_le_div lp).mpr (Real.log_le_log (by linarith) full)
    have ub := analytic dom
    simp only [upperFunction,ite_eq_right (not_lt.mpr hr)] at ub
    change _≤1.000001*(c₀*(1+max 0 (r-3)^2/4)/r + 0.00012*co*damping r/min 1 r)
    rw [min_eq_left r1,div_one]
    change mass D ps true / density t ps ≤ c₀*(1+max 0 (r-3)^2/4)/r+0.00012*co*damping r at ub
    apply ub.trans
    have dam : 0≤damping r := by unfold damping; positivity
    nlinarith only [mul_nonneg hco dam,div_nonneg (mul_nonneg cpos.le (by positivity : 0≤1+max 0 (r-3)^2/4)) rp.le]
  · have lt := lt_of_not_ge full
    have r1 : r<1 := (div_lt_one lp).mpr (Real.log_lt_log (by linarith) lt)
    let keep := fun (p : ℕ) => (p:ℝ)<D
    let cut := ps.filter fun p => decide (keep p)
    have prime : ∀ p∈ps, p.Prime := fun p h => (p_ok p h).1
    have dom : Domain cut D D := domain_of_ratio ratio (ord.filter _) (fun p h =>
      ⟨prime p (List.mem_filter.mp h).1,(p_ok p (List.mem_filter.mp h).1).2.1,of_decide_eq_true (List.mem_filter.mp h).2⟩) d2 le_rfl
    have ub := analytic dom
    rw [div_self ld.ne'] at ub
    norm_num [upperFunction,damping] at ub
    have factors := ExplicitPrimeEstimates.ratio_130 theta (ps.toFinset.filter (fun p => ¬keep p)) hD lt.le (fun p h => by
      have a := mem_filter.mp h; have hpr := p_ok p (List.mem_toFinset.mp a.1)
      exact ⟨hpr.1,le_of_not_gt a.2,hpr.2.2.le⟩)
    have vr : density t cut/density t ps≤1.000001/r := by
      rw [density_ratio ord.nodup prime keep]
      exact factors.trans_eq (by unfold r; field_simp)
    have pcut := positive_density (ps:=cut) (fun p h => prime p (List.mem_filter.mp h).1)
    have pc := positive_density prime
    have nonnegative : 0≤density t cut/density t ps := div_nonneg pcut.le pc.le
    have tmp := mul_le_mul ub vr nonnegative (by positivity)
    rw [truncate_level D ps ord]
    change mass D cut true / density t ps ≤ _
    have regroup : mass D cut true / density t ps = (mass D cut true / density t cut)*(density t cut/density t ps) := by field_simp
    rw [regroup]
    apply tmp.trans_eq
    change _ = 1.000001*(c₀*(1+max 0 (r-3)^2/4)/r + 0.00012*co*damping r/min 1 r)
    rw [min_eq_right r1.le,max_eq_left (by linarith : r-3≤0)]
    have d : damping r=1 := by
      unfold damping
      rw [min_eq_left ((one_le_div rp).mpr (by linarith)),max_eq_left (by linarith : r-2≤0)]
      simp
    rw [d]; ring

theorem clipped_upper_with {co : ℝ} (theta : DyadicPrimeMass.Theta4) (root : ExplicitPrimeEstimates.ThetaRoot) (hco : 0≤co) (analytic : UpperMassBound co)
    {ps : List ℕ} {z D : ℝ} (ord : ps.Pairwise (· > ·))
    (p_ok : ∀ p∈ps, p.Prime ∧ Real.exp 15≤(p:ℝ) ∧ (p:ℝ)<z)
    (hz : 2≤z) (hD : Real.exp 130 ≤ D) (hr : Real.log D/Real.log z≤3.5) :
    let r := Real.log D/Real.log z
    mass D ps true/density t ps ≤ 1.000001*(c₀*(1+max 0 (r-3)^2/4)/r + 0.00012*co*damping r/min 1 r) :=
  clipped_upper_with_ratio theta (bjsProductRatio_of_root theta root) hco analytic ord p_ok hz hD hr

open NestedModel NestedQuadrature

private abbrev prime_range := legendrePrivate% LegendreP2.NestedBJSTail LegendreP2.NestedBJS prime_range
private abbrev mean_eq := legendrePrivate% LegendreP2.NestedBJSTail LegendreP2.NestedBJS mean_eq
private abbrev parameters := legendrePrivate% LegendreP2.NestedBJSTail LegendreP2.NestedBJS parameters

theorem base_bounds_with_ratio {co ce : ℝ} (ratio : BJSProductRatio) (hco : 0≤co)
    (up : UpperMassBound co) (low : LowerMassBound ce)
    {n : ℕ} (hn : 2≤n) (hl : 8900≤L n) :
    repairedLower ce ≤ largeMean n 1 false ∧ largeMean n 1 true ≤ c₀/3+co*0.00012 := by
  have ⟨hx,hz,zlog,_⟩ := parameters hn hl
  have dp : 0<level n 1 := by simp [level,Real.rpow_pos_of_pos hx]
  have lg : Real.log (level n 1)=(G:ℝ)*L n := by
    rw [level,ite_eq_left rfl,Real.log_rpow hx]; norm_num [NestedGeometry.G,G]; rfl
  have dom : Domain (ordinary n) (z n) (level n 1) := domain_of_ratio ratio (Finset.sortedGT_sort _).pairwise (prime_range n) hz
    ((Real.log_le_log_iff (by linarith : 0<z n) dp).mp (by rw [zlog,lg]; norm_num [u,G]; linarith))
  have s : Real.log (level n 1)/Real.log (z n)=s₀ := by rw [lg,zlog]; norm_num [s₀,G,u]; field_simp; ring
  have s2 : (2:ℝ) ≤ s₀ := by norm_num [s₀]
  have h₁ := low dom (s ▸ s2)
  have h₂ := up dom
  dsimp only at h₁ h₂
  rw [s] at h₁ h₂
  rw [mean_eq,mean_eq]
  have damp : NestedBJS.damping s₀ = (3/s₀)*Real.exp (2-s₀) := by
    unfold NestedBJS.damping
    rw [min_eq_right (by norm_num [s₀]),max_eq_right (by norm_num [s₀]),neg_sub]
  have one : NestedBJS.damping s₀ ≤ 1 := by
    rw [damp]
    simpa using mul_le_mul (by norm_num [s₀] : 3/s₀ ≤ 1)
      (Real.exp_le_one_iff.mpr (by norm_num [s₀] : 2-s₀ ≤ 0))
      (Real.exp_pos _).le (by norm_num)
  refine ⟨?_,?_⟩
  · unfold repairedLower; unfold lowerFunction at h₁; rw [damp] at h₁; linarith only [h₁]
  · rw [upperFunction,ite_eq_left (by norm_num [s₀])] at h₂
    have sc := mul_le_mul_of_nonneg_left one (mul_nonneg (by norm_num : (0:ℝ)≤0.00012) hco)
    linarith only [h₂,sc]

theorem base_bounds_with {co ce : ℝ} (theta : DyadicPrimeMass.Theta4) (root : ExplicitPrimeEstimates.ThetaRoot) (hco : 0≤co)
    (up : UpperMassBound co) (low : LowerMassBound ce)
    {n : ℕ} (hn : 2≤n) (hl : 8900≤L n) :
    repairedLower ce ≤ largeMean n 1 false ∧ largeMean n 1 true ≤ c₀/3+co*0.00012 :=
  base_bounds_with_ratio (bjsProductRatio_of_root theta root) hco up low hn hl

theorem marked_bounds_with_ratio {co : ℝ} (theta : DyadicPrimeMass.Theta4) (ratio : BJSProductRatio) (hco : 0≤co) (up : UpperMassBound co)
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
    rw [level,ite_eq_right pr.ne_one,Real.log_div (Real.rpow_pos_of_pos hx _).ne' pp.ne',Real.log_rpow hx]
    change min (0.55:ℝ) (2*(14/29)-x)*L n-Real.log p = _
    rw [←eqp]; dsimp [rate]; norm_num [G,beta]; ring
  have rlow : 0.0147≤rate := by
    apply le_sub_iff_add_le.mpr
    apply le_min <;> norm_num [v,b,G,beta] at xv ⊢ <;> linarith
  have e130 : Real.exp 130≤level n p := (Real.le_log_iff_exp_le (by
    rw [level,ite_eq_right pr.ne_one]; positivity)).mp (by rw [lg]; nlinarith only [mul_le_mul rlow hl (by norm_num) (by linarith)])
  have rr : Real.log (level n p)/Real.log (z n)=R x := by
    rw [lg,zlog]; unfold R; dsimp [rate]; field_simp [Lp.ne']
  have rcap : R x≤3.5 := by
    apply (div_le_iff₀ (by norm_num [u] : 0<(u:ℝ))).mpr
    apply (sub_le_sub_right (min_le_left (G:ℝ) (2*(beta:ℝ)-x)) x).trans
    norm_num [u,G] at ux ⊢; linarith
  have bound := clipped_upper_with_ratio theta ratio hco up (Finset.sortedGT_sort _).pairwise (prime_range n) hz e130 (rr ▸ rcap)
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
  unfold NestedBJS.damping qWeight wWeight; ring

theorem marked_bounds_with {co : ℝ} (theta : DyadicPrimeMass.Theta4) (root : ExplicitPrimeEstimates.ThetaRoot) (hco : 0≤co) (up : UpperMassBound co)
    {n : ℕ} (hn : 2≤n) (hl : 8900≤L n) {p : ℕ} (hp : p∈marked n) :
    let x:=Real.log p/L n
    Richert.unitCharge (y n) p*largeMean n p true ≤ 1.000001*(c₀*qWeight x+0.00012*co*wWeight x) :=
  marked_bounds_with_ratio theta (bjsProductRatio_of_root theta root) hco up hn hl hp

end Sieve

open Finset NestedConclusion NestedAssembly NestedModel NestedQuadrature
open scoped Classical

private abbrev damp_at_s := legendrePrivate% LegendreP2.NestedRepairedModel LegendreP2.NestedAssembly damp_at_s
private abbrev combine_gap := legendrePrivate% LegendreP2.NestedRepairedModel LegendreP2.NestedAssembly combine_gap

private theorem marked_sums (theta : DyadicPrimeMass.Theta4) {n : ℕ} (hl : 8900≤L n) :
    (∑ p∈marked n,(p:ℝ)⁻¹*qWeight (Real.log p/L n)) < 0.246150 ∧
    (∑ p∈marked n,(p:ℝ)⁻¹*wWeight (Real.log p/L n)) < 0.316605 :=
  Quadrature.full_prime_sums theta hl (marked n) (by
    intro p h; obtain ⟨hm,hz⟩ := mem_filter.mp h
    obtain ⟨hlt,hpr⟩ := Nat.mem_primesBelow.mp hm
    exact ⟨hpr,hz,(Nat.lt_ceil.mp hlt).le⟩)

/-- Positive normalized lower sieve minus the complete marked upper term,
with the same Euler constant on both terms of the difference. -/
theorem repaired_gap {co ce : ℝ} (theta : DyadicPrimeMass.Theta4) {n : ℕ} (hl : 8900≤L n)
    (hc : 0≤co) (ho : co≤136) (he : ce≤140) :
    0.0051923 ≤ (3-2.104)*repairedLower ce-repairedMark co n := by
  let A : ℝ := (3-2.104)/s₀
  let D : ℝ := (3-2.104)*(3/s₀)
  let q := ∑ p∈marked n,(p:ℝ)⁻¹*qWeight (Real.log p/L n)
  let w := ∑ p∈marked n,(p:ℝ)⁻¹*wWeight (Real.log p/L n)
  have h := marked_sums theta hl
  have qcap : q≤0.246150 := h.1.le
  have wcap : w≤0.316605 := h.2.le
  have lg := (MainTerm.log_bounds (213/62) (12341577/10000000) 2 25 (by norm_num)
    (by decide +kernel) (by decide +kernel)).1.le
  push_cast at lg
  have logs : 12341577/10000000≤Real.log (s₀-1) := by
    rw [show s₀-1=213/62 by norm_num [s₀]]; exact lg
  have a₀ : 0≤A := by norm_num [A,s₀]
  have d₀ : 0≤D := by norm_num [D,s₀]
  have f := sub_le_sub (mul_le_mul_of_nonneg_left logs a₀)
    (mul_le_mul_of_nonneg_left qcap (by norm_num : (0:ℝ)≤1.000001))
  have fg := mul_le_mul (show (3.562:ℝ)≤c₀ from gamma_lower) f
    (by norm_num [A,s₀]) (by dsimp [c₀]; positivity)
  have eloss := (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left damp_at_s (by norm_num : (0:ℝ)≤140))
  have oloss := (mul_le_mul_of_nonneg_left wcap hc).trans
    (mul_le_mul_of_nonneg_right ho (by norm_num : (0:ℝ)≤0.316605))
  have allLoss := add_le_add (mul_le_mul_of_nonneg_left eloss d₀)
    (mul_le_mul_of_nonneg_left oloss (by norm_num : (0:ℝ)≤1.000001))
  have combined := sub_le_sub fg (mul_le_mul_of_nonneg_left allLoss (by norm_num : (0:ℝ)≤0.00012))
  apply le_trans (b:=3.562*(A*(12341577/10000000)-1.000001*0.246150)-
    0.00012*(D*(140*0.08756)+1.000001*(136*0.316605))) (by norm_num [A,D,s₀])
  convert combined using 1
  dsimp only [A,D,repairedLower,repairedMark,q,w]; ring

/-- Revised coefficients from an ordinary linear-sieve estimate imply a
concrete lower bound on the actual main term, uniformly in n. -/
theorem repaired_main {co ce : ℝ} (theta : DyadicPrimeMass.Theta4) {n : ℕ} (hl : 8900≤L n)
    (hc : 0≤co) (ho : co≤136) (he : ce≤140)
    (lo : repairedLower ce ≤ largeMean n 1 false)
    (hi : largeMean n 1 true ≤ c₀/3+co*0.00012)
    (upper : ∀ p∈marked n, let x:=Real.log p/L n; Richert.unitCharge (y n) p * largeMean n p true ≤
        1.000001*(c₀*qWeight x+0.00012*co*wWeight x)) :
    0.002196*volume n ≤ combine n (main n) := by
  have small := certified_small_means hl
  have cu : c₀ ≤ 3.563 := gamma_upper.le
  have bound : c₀/3+co*0.00012 ≤ 1.204 := by linarith only [ho,cu]
  have model := repaired_gap theta hl hc ho he
  have marks := repaired_marks_of_pointwise upper
  have cg := combine_gap ⟨small.1.le,small.2.le⟩ (small_brackets n) (hi.trans bound)
    (by linarith only [model,lo,marks] : 0.0051923 ≤ 0.896*largeMean n 1 false-marksMean n)
  rw [main_exact,mul_comm _ (volume n)]
  have vp : 0 ≤ volume n := mul_nonneg (by positivity)
    (BlockSieve.V_pos (fun p hp => (Nat.mem_primesBelow.mp hp).2)).le
  simpa only [show 3-(b:ℝ)=0.896 by norm_num [b]] using
    mul_le_mul_of_nonneg_left cg vp

/-- The checked unbounded main term under the shared Chebyshev estimates. -/
theorem square_main_from_ratio (theta : DyadicPrimeMass.Theta4)
    (ratio : BJSProductRatio) {n : ℕ} (hn : 2 ≤ n) (hl : 8900 ≤ L n) :
    0.002196*volume n ≤ combine n (main n) := by
  have actual := NestedLayers.componentBounds (C:=NestedDirectTau.coefficient) (by
    intro k hk
    have bound := DirectGrid.uniform hk
    simpa only [NestedDirectTau.coefficient,show k-1+1=k by omega] using bound)
  have raw := NestedDirectTau.raw NestedLayers.normalized_sieve.2 actual
  obtain ⟨up, low⟩ := NestedBJS.repaired_mass_bounds NestedLayers.normalized_sieve.1 raw
    (NestedDirectTau.sum_bounds.1.trans (by norm_num)) (NestedDirectTau.sum_bounds.2.trans (by norm_num))
  obtain ⟨lo, hi⟩ := Sieve.base_bounds_with_ratio ratio (by norm_num : (0:ℝ)≤136) up low hn hl
  exact repaired_main theta hl (by norm_num) (by norm_num) (by norm_num) lo hi
    (fun _ hp => Sieve.marked_bounds_with_ratio theta ratio (by norm_num) up hn hl hp)

theorem square_main_from_theta (theta : DyadicPrimeMass.Theta4)
    (root : ExplicitPrimeEstimates.ThetaRoot) {n : ℕ} (hn : 2 ≤ n) (hl : 8900 ≤ L n) :
    0.002196*volume n ≤ combine n (main n) :=
  square_main_from_ratio theta (bjsProductRatio_of_root theta root) hn hl


end
end OppermannP2.TailNestedMain
