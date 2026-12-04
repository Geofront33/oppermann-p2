module

public import LegendreP2.NestedFirstLayer

@[expose] public section

namespace LegendreP2.NestedBJS
open Finset NestedWeights NestedFirstFailure NestedAssembly
open scoped Classical
noncomputable section

abbrev t := NestedDivisors.reciprocal

def mass (D : ℝ) (ps : List ℕ) (b : Bool) := total (· * ·) (fun (a p : ℕ) => (a:ℝ)*p^3<D) t 1 b ps

def layerSum (D : ℝ) (ps : List ℕ) (b : Bool) :=
  ∑ k ∈ range (ps.length+1), if decide (k%2=1)=b then layer D ps k else 0

def upperFunction (s : ℝ) := if 3.5<s then c₀/3 else c₀*(1+max 0 (s-3)^2/4)/s

def lowerFunction (s : ℝ) := c₀*Real.log (s-1)/s

def damping (s : ℝ) := min 1 (3/s)*Real.exp (-max 0 (s-2))

/-- The dimension-one multiplication hypothesis on the very prime list
used in BJS (29), imposed at all intermediate endpoints 1<a<v≤z.
Taking v=z gives the displayed hypothesis of Lemma 11. The uniform
version also applies at each successive prime in its induction. -/
structure Domain (ps : List ℕ) (z D : ℝ) : Prop where
  ordered : ps.Pairwise (· > ·)
  elements : ∀ p∈ps, p.Prime ∧ (p:ℝ)<z
  z_ge_two : 2≤z
  z_le_level : z≤D
  product_bound : ∀ a v : ℝ, 1<a → a<v → v≤z →
    (BlockSieve.V (ps.toFinset.filter (fun p : ℕ => a≤(p:ℝ) ∧ (p:ℝ)<v)))⁻¹ ≤ 1.0001199*Real.log v/Real.log a

/-- Conditional analytic input using the numerical factors printed in Table 1.
BJS Proposition 13 separates the two parities and Lemma 14 describes
their constants. Table 1 reports 109/110 at 1/ε=2000 and the text following
(11) asserts monotonicity. `NestedTau.published_sums_exceeded` directly
shows the prescribed computation from (31) and Table 2 exceeds both
numbers; the corresponding sieve inequality is left as a hypothesis.
`upperFunction` and `lowerFunction` include the elementary envelopes used
in the manuscript. The first-layer estimate has a separate kernel proof.
Source: https://arxiv.org/html/2207.09452v6#S2.SS4 . -/
structure Proposition13Estimates : Prop where
  upper : ∀ {ps z D}, Domain ps z D → let s:=Real.log D/Real.log z
    layerSum D ps true ≤ density t ps*(upperFunction s+0.00012*109*damping s-1)
  lower : ∀ {ps z D}, Domain ps z D → let s:=Real.log D/Real.log z
    2≤s → layerSum D ps false ≤ density t ps*(1-lowerFunction s+0.00012*110*damping s)

theorem domain_of_dusart {C : ℝ} (hd : Cutpoints.Dusart56 C) {ps : List ℕ} (ord : ps.Pairwise (· > ·)) {z D : ℝ}
    (p_ok : ∀ p∈ps, p.Prime ∧ Real.exp 15 ≤ (p:ℝ) ∧ (p:ℝ)<z) (hz : 2≤z) (hD : z≤D) : Domain ps z D := by
  refine ⟨ord,fun p h => ⟨(p_ok p h).1,(p_ok p h).2.2⟩,hz,hD,?_⟩
  intro a v ha hav _
  exact (MertensProduct.bjs_hypothesis hd _ ha hav (fun p hp => by
    obtain ⟨pm,lo,hi⟩ := mem_filter.mp hp
    obtain ⟨h,h',_⟩ := p_ok p (List.mem_toFinset.mp pm)
    exact ⟨h,h',lo,hi⟩)).le

theorem mass_upper (analytic : Proposition13Estimates) {ps : List ℕ} {z D : ℝ} (dom : Domain ps z D) :
    mass D ps true/density t ps ≤ upperFunction (Real.log D/Real.log z)+0.00012*109*damping (Real.log D/Real.log z) := by
  have pos : 0<density t ps := by
    apply List.prod_pos; intro x h; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (dom.elements p hp).1.one_lt))
  apply (div_le_iff₀ pos).mpr
  rw [mass,expansion D ps dom.ordered]
  change density t ps+1*layerSum D ps true≤_
  linarith only [analytic.upper dom]

theorem mass_lower (analytic : Proposition13Estimates) {ps : List ℕ} {z D : ℝ} (dom : Domain ps z D)
    (hs : 2≤Real.log D/Real.log z) :
    lowerFunction (Real.log D/Real.log z)-0.00012*110*damping (Real.log D/Real.log z) ≤ mass D ps false/density t ps := by
  have pos : 0<density t ps := by
    apply List.prod_pos; intro x h; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (dom.elements p hp).1.one_lt))
  apply (le_div_iff₀ pos).mpr
  rw [mass,expansion D ps dom.ordered]
  change _≤density t ps+(-1)*layerSum D ps false
  linarith only [analytic.lower dom hs]

/-- For an upper sieve the first cubic test removes every prime at or
above the level. Restricting the input Euler product is then exact. -/
theorem truncate_level (D : ℝ) (ps : List ℕ) (ord : ps.Pairwise (· > ·)) :
    mass D ps true = mass D (ps.filter fun p => (p:ℝ)<D) true := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    by_cases h : (p:ℝ)<D
    · have kept : ps.filter (fun (q : ℕ) => (q:ℝ)<D)=ps := List.filter_eq_self.mpr (fun q hq => by
        simpa using (by exact_mod_cast head q hq : (q:ℝ)<p).trans h)
      rw [List.filter_cons_of_pos (by simpa using h),kept]
    · have notest : ¬(p:ℝ)^3<D := by
        have cube : p ≤ p^3 := Nat.le_self_pow (by decide) _
        have cast : (p:ℝ)≤(p:ℝ)^3 := by exact_mod_cast cube
        simpa using not_lt.mpr ((le_of_not_gt h).trans cast)
      rw [List.filter_cons_of_neg (by simpa using h),←ih tail]
      unfold mass; rw [cons_eq]; simp [notest]

private theorem positive_density {ps : List ℕ} (pr : ∀ p∈ps, p.Prime) : 0<density t ps := by
  apply List.prod_pos; intro x h; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (pr p hp).one_lt))

/-- Normalized BJS upper estimate with an explicit coefficient. -/
def UpperMassBound (co : ℝ) : Prop := ∀ {ps z D}, Domain ps z D → let s:=Real.log D/Real.log z
  mass D ps true/density t ps ≤ upperFunction s+0.00012*co*damping s

/-- Normalized BJS lower estimate with an explicit coefficient. -/
def LowerMassBound (ce : ℝ) : Prop := ∀ {ps z D}, Domain ps z D → let s:=Real.log D/Real.log z
  2≤s → lowerFunction s-0.00012*ce*damping s ≤ mass D ps false/density t ps

/-- The upper bound for either order of z and D. For levels below z, the
cubic support is unchanged by truncation and the missing Euler factors cost
at most 1.000001 times log z/log D. -/
theorem clipped_upper_with {C co : ℝ} (hd : Cutpoints.Dusart56 C) (hco : 0≤co) (analytic : UpperMassBound co)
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
  · have dom := domain_of_dusart hd ord p_ok hz full
    have r1 : 1≤r := (one_le_div lp).mpr (Real.log_le_log (by linarith) full)
    have ub := analytic dom
    simp only [upperFunction,if_neg (not_lt.mpr hr)] at ub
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
    have dom : Domain cut D D := domain_of_dusart hd (ord.filter _) (fun p h =>
      ⟨prime p (List.mem_filter.mp h).1,(p_ok p (List.mem_filter.mp h).1).2.1,of_decide_eq_true (List.mem_filter.mp h).2⟩) d2 le_rfl
    have ub := analytic dom
    rw [div_self ld.ne'] at ub
    norm_num [upperFunction,damping] at ub
    have factors := MertensProduct.ratio_130 hd (ps.toFinset.filter (fun p => ¬keep p)) hD lt.le (fun p h => by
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


theorem clipped_upper {C : ℝ} (hd : Cutpoints.Dusart56 C) (analytic : Proposition13Estimates)
    {ps : List ℕ} {z D : ℝ} (ord : ps.Pairwise (· > ·))
    (p_ok : ∀ p∈ps, p.Prime ∧ Real.exp 15≤(p:ℝ) ∧ (p:ℝ)<z)
    (hz : 2≤z) (hD : Real.exp 130 ≤ D) (hr : Real.log D/Real.log z≤3.5) :
    let r := Real.log D/Real.log z
    mass D ps true/density t ps ≤ 1.000001*(c₀*(1+max 0 (r-3)^2/4)/r + 0.00012*109*damping r/min 1 r) :=
  clipped_upper_with hd (co:=109) (by norm_num) (fun dom => mass_upper analytic dom) ord p_ok hz hD hr

end
end LegendreP2.NestedBJS
