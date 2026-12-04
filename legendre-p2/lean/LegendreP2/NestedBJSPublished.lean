module

public import LegendreP2.NestedSieveFunctions
public import LegendreP2.NestedBJSTail

@[expose] public section

namespace LegendreP2.NestedBJS
open NestedFirstFailure NestedAssembly NestedConclusion
noncomputable section

/-- The y_j of BJS (28) is the square root of D divided by the product
including p_j. Equality fails the strict test, as required by y_j≤p_j. -/
theorem bjs_cubic_test {D : ℝ} {A p : ℕ} (hA : 0<A) (hp : 0<p) :
    (p:ℝ)<Real.sqrt (D/((A:ℝ)*p)) ↔ (A:ℝ)*p^3<D := by
  rw [Real.lt_sqrt (Nat.cast_nonneg _),lt_div_iff₀ (by positivity)]
  ring_nf

/-- BJS (7) with its three explicit endpoint conventions. -/
def h7 (s : ℝ) := if s≤2 then Real.exp (-2) else if s≤3 then Real.exp (-s) else (3/s)*Real.exp (-s)

theorem damping_eq_h7 {s : ℝ} (hs : 1≤s) : Real.exp 2*h7 s=damping s := by
  have sp : 0<s := by linarith
  unfold h7 damping
  by_cases s2 : s≤2
  · rw [if_pos s2,min_eq_left ((one_le_div sp).mpr (by linarith)),max_eq_left (by linarith : s-2≤0),←Real.exp_add]
    norm_num
  rw [if_neg s2,max_eq_right (by linarith : 0≤s-2),neg_sub]
  by_cases s3 : s≤3
  · rw [if_pos s3,min_eq_left ((one_le_div sp).mpr s3),←Real.exp_add]; simp [sub_eq_add_neg]
  · rw [if_neg s3,min_eq_right ((div_le_one sp).mpr (le_of_not_ge s3))]
    rw [mul_left_comm,←Real.exp_add]; simp [sub_eq_add_neg]

/-- Proposition 13 at g(d)=1/d using the two factors as printed in Table 1.
The numerical upper bounds on the prescribed tau series fail the audit in
`NestedTau.tsum_intervals`; this declaration is a conditional input. `domain`
already includes the uniform K=1.0001199 in the strict range (30). There
is no prescribed minimum prime in Lemma 11, apart from primality, and its
condition 0≤g(p)<1 is automatic here. The upper case has z≤D; the lower
case additionally has 2≤log D/log z. The accepted preprint is arXiv
2207.09452v6 (§2.4); DOI 10.1142/S1793042125501192. -/
def PublishedBJS : Prop := ∃ (F f : ℝ → ℝ) (Co Ce : ℝ), SieveFunctions F f ∧ Co≤109 ∧ Ce≤110 ∧
  (∀ {ps z D}, Domain ps z D → let s:=Real.log D/Real.log z
    mass D ps true < density t ps*(F s+0.00012*Co*(Real.exp 2*h7 s))) ∧
  (∀ {ps z D}, Domain ps z D → let s:=Real.log D/Real.log z
    2≤s → density t ps*(f s-0.00012*Ce*(Real.exp 2*h7 s)) < mass D ps false)

/-- Transport from the estimate with the standard sieve functions to the
explicit finite-layer estimates. No independent bound for F or f is used. -/
theorem published_to_estimates (src : PublishedBJS) : Proposition13Estimates := by
  obtain ⟨F,f,Co,Ce,sys,hco,hce,up,lo⟩ := src
  have domain_pos {ps z D} (dom : Domain ps z D) : 0<density t ps ∧ 1≤Real.log D/Real.log z := by
    constructor
    · apply List.prod_pos; intro x h; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (dom.elements p hp).1.one_lt))
    · have zz := dom.z_ge_two
      exact (one_le_div (Real.log_pos (by linarith))).mpr (Real.log_le_log (by linarith) dom.z_le_level)
  constructor
  · intro ps z D dom
    have ⟨pos,hs⟩ := domain_pos dom
    have raw := up dom
    dsimp only at raw ⊢
    rw [mass,expansion D ps dom.ordered,damping_eq_h7 hs] at raw
    change density t ps+1*layerSum D ps true< _ at raw
    have non : 0≤damping (Real.log D/Real.log z) := mul_nonneg (le_min zero_le_one (div_nonneg (by norm_num) (zero_le_one.trans hs))) (Real.exp_pos _).le
    have df := mul_le_mul_of_nonneg_left (upper_envelope sys hs) pos.le
    have dc := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hco non) pos.le
    linarith only [raw,df,dc]
  · intro ps z D dom
    dsimp only
    intro hs₂
    have ⟨pos,hs⟩ := domain_pos dom
    have raw := lo dom hs₂
    rw [mass,expansion D ps dom.ordered,damping_eq_h7 hs] at raw
    change _<density t ps+(-1)*layerSum D ps false at raw
    have non : 0≤damping (Real.log D/Real.log z) := mul_nonneg (le_min zero_le_one (div_nonneg (by norm_num) (zero_le_one.trans hs))) (Real.exp_pos _).le
    have df := mul_le_mul_of_nonneg_left (lower_envelope sys hs₂) pos.le
    have dc := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hce non) pos.le
    linarith only [raw,df,dc]

/-- The square-window theorem from the two original literature inputs. -/
theorem inSquare_of_dusart_and_bjs {C : ℝ} (hd : Cutpoints.Dusart56 C) (bjs : PublishedBJS)
    {n : ℕ} (hn : 2≤n) (hl : 8900≤L n) : InSquare n :=
  inSquare_of_published_estimates hd (published_to_estimates bjs) hn hl

end
end LegendreP2.NestedBJS
