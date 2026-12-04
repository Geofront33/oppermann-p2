module

public import LegendreP2.CorrectedTail
public import LegendreP2.NestedLayerRecurrence
public import LegendreP2.NestedTauAudit

@[expose] public section

namespace LegendreP2.NestedBJS
open Finset NestedFirstFailure NestedTau
open scoped Classical
noncomputable section

private theorem domain_pos {ps z D} (dom : Domain ps z D) :
    0<density t ps ∧ 1≤Real.log D/Real.log z ∧ 0<Real.log z := by
  have zz := dom.z_ge_two
  have hz := Real.log_pos (by linarith : 1<z)
  refine ⟨?_,(one_le_div hz).mpr (Real.log_le_log (by linarith) dom.z_le_level),hz⟩
  apply List.prod_pos; intro x h; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (dom.elements p hp).1.one_lt))

/-- BJS (15), including the support cutoff s=3. -/
def fOne (s : ℝ) := max 0 (3/s-1)

/-- The n=1 case of corrected Lemma 11 follows from the finite Euler
product hypothesis without assuming any analytic sieve theorem. -/
theorem bound_first {ps z D} (dom : Domain ps z D) :
    let s:=Real.log D/Real.log z
    layer D ps 1 < density t ps*(fOne s + (eps:ℝ)*tau (eps:ℝ) (gamma true) 0*damping s) := by
  dsimp only
  let s:=Real.log D/Real.log z
  let a:=Real.exp (Real.log D/3)
  obtain ⟨vp,s1,lz⟩ := domain_pos dom
  have zz := dom.z_ge_two; have zd := dom.z_le_level
  have dp : 0<D := by linarith
  have lg := Real.log_pos (show 1<D by linarith)
  have az : 1<a := Real.one_lt_exp_iff.mpr (by positivity)
  have a3 : a^3=D := by
    rw [show a=Real.exp (Real.log D/3) by rfl,←Real.exp_nat_mul]; convert Real.exp_log dp using 2; ring
  have la : Real.log a=Real.log D/3 := Real.log_exp _
  have sp : 0<s := zero_lt_one.trans_le s1
  have de : 0<damping s := by dsimp [damping]; positivity
  have posE : (0:ℝ)<(eps:ℝ) := by norm_num [eps]
  change layer D ps 1 < density t ps*(fOne s+(eps:ℝ)*3*damping s)
  by_cases short : a<z
  · let keep := fun (p : ℕ) => (p:ℝ)^3<D
    have iff' (p : ℕ) : ¬keep p ↔ a≤(p:ℝ) := by
      dsimp only [keep]; rw [←a3,not_lt]; constructor
      · exact fun h => le_of_not_gt (fun c => (not_lt.mpr h) (pow_lt_pow_left₀ c (Nat.cast_nonneg _) (by decide)))
      · exact fun h => pow_le_pow_left₀ (zero_le_one.trans az.le) h _
    have same : ps.toFinset.filter (fun p => ¬keep p) = ps.toFinset.filter (fun (p:ℕ) => a≤(p:ℝ) ∧ (p:ℝ)<z) := by
      ext p; simp only [mem_filter,List.mem_toFinset,iff']; exact and_congr_right (fun h => (and_iff_left (dom.elements p h).2).symm)
    have product' := dom.product_bound a z az short le_rfl
    rw [←same,la] at product'
    have ratio := layer_one_ratio dom.ordered (fun p h => (dom.elements p h).1) (by linarith : 1<D) (by linarith : 1<z)
      (by rw [density_ratio dom.ordered.nodup (fun p h => (dom.elements p h).1) keep]; exact product')
    have s3 : s≤3 := (div_le_iff₀ lz).mpr (by have h := Real.log_le_log (zero_lt_one.trans az) short.le; rw [la] at h; linarith)
    have bdry := gamma_low_boundary s1 s3
    have h2 : h7 2=Real.exp (-2) := by norm_num [h7]
    rw [h2] at bdry
    have mult := mul_le_mul_of_nonneg_left bdry (Real.exp_pos 2).le
    have inv : 1/s≤damping s := by
      rw [←damping_eq_h7 s1]
      have id : Real.exp 2*Real.exp (-2)=1 := by rw [←Real.exp_add]; norm_num
      have u : Real.exp 2*(3/s*Real.exp (-2))=3/s := by calc
        _=3/s*(Real.exp 2*Real.exp (-2)) := by ring
        _=_ := by rw [id,mul_one]
      rw [u] at mult
      change 3/s ≤ Real.exp 2*(3*h7 s) at mult
      change 1/s ≤ Real.exp 2*h7 s
      calc
        1/s = (3/s)/3 := by ring
        _ ≤ (Real.exp 2*(3*h7 s))/3 := div_le_div_of_nonneg_right mult (by norm_num)
        _ = Real.exp 2*h7 s := by ring
    have tight : 0.0001199*(3/s)<(eps:ℝ)*(3/s) := mul_lt_mul_of_pos_right (by norm_num [eps]) (by positivity)
    have v := mul_le_mul_of_nonneg_left inv (by positivity : 0≤(eps:ℝ)*3)
    have f := le_max_right (0:ℝ) (3/s-1)
    rw [mul_comm (density t ps)]
    apply (div_lt_iff₀ vp).mp
    change layer D ps 1 / density t ps < _
    change layer D ps 1 / density t ps ≤ 3*1.0001199/s-1 at ratio
    calc
      _ ≤ 3*1.0001199/s-1 := ratio
      _ = (3/s-1)+0.0001199*(3/s) := by ring
      _ < fOne s+(eps:ℝ)*(3/s) := add_lt_add_of_le_of_lt f tight
      _ = fOne s+(eps:ℝ)*3*(1/s) := by ring
      _ ≤ _ := add_le_add le_rfl v
  · have keep : ps.filter (fun (p:ℕ) => (p:ℝ)^3<D)=ps := List.filter_eq_self.mpr (fun p h => by
      apply decide_eq_true; rw [←a3]; exact pow_lt_pow_left₀ ((dom.elements p h).2.trans_le (le_of_not_gt short)) (Nat.cast_nonneg _) (by decide))
    rw [layer_one _ _ dom.ordered,keep,sub_self]
    exact mul_pos vp (add_pos_of_nonneg_of_pos (le_max_left ..) (by positivity))

/-- Corrected parity identities (13)–(14) with the even series for f.
F and f in the application satisfy the delay equations separately. -/
structure LayerFunctions (F f : ℝ→ℝ) (fn : ℕ→ℝ→ℝ) : Prop where
  first : ∀ s, 1≤s → fn 1 s=fOne s
  odd : ∀ s, 1≤s → HasSum (fun j : ℕ => fn (2*j+1) s) (F s-1)
  even : ∀ s, 2≤s → HasSum (fun j : ℕ => fn (2*j+2) s) (1-f s)
  nonnegative : ∀ k s, 1≤k → 1≤s → (k%2=0 → 2≤s) → 0≤fn k s

/-- The higher-layer part of BJS Lemma 11, with γ in the lower bands
corrected as in Lemma 9. The first layer is proved independently above. -/
def HigherLayers (fn : ℕ→ℝ→ℝ) : Prop := ∀ {ps z D}, Domain ps z D → ∀ k, 2≤k → let s:=Real.log D/Real.log z
  (k%2=0 → 2≤s) → layer D ps k < density t ps*(fn k s+(eps:ℝ)*tau (eps:ℝ) (gamma true) (k-1)*damping s)

private theorem layer_zero (D : ℝ) (ps : List ℕ) : layer D ps 0=0 := by
  apply sum_eq_zero; intro xs _
  cases xs with
  | nil => simp [first]
  | cons x xs => simp

private theorem layer_above {D : ℝ} {ps : List ℕ} {k : ℕ} (big : ps.length<k) : layer D ps k=0 := by
  apply sum_eq_zero; intro xs h
  have le := (List.mem_sublists'.mp (List.mem_toFinset.mp h)).length_le
  simp [show xs.length≠k by omega]

private theorem pairs (g : ℕ→ℝ) (N : ℕ) : ∑ i ∈ range (2*N), g (i+1)=∑ j ∈ range N,(g (2*j+1)+g (2*j+2)) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ]; ring

private theorem layerSum_pairs (D : ℝ) (ps : List ℕ) (b : Bool) :
    layerSum D ps b=∑ j ∈ range (ps.length+1),layer D ps (2*j+(if b then 1 else 2)) := by
  let N := ps.length+1
  let g (k : ℕ) := if decide (k%2=1)=b then layer D ps k else 0
  change ∑ k ∈ range N,g k=_
  have extra : (∑ k ∈ range N,g k) = ∑ k ∈ range (2*N+1),g k := by
    apply sum_subset (range_mono (by omega))
    intro k _ h; have cut : ps.length<k := by dsimp [N] at h; rw [mem_range] at h; omega
    simp [g,layer_above cut]
  rw [extra,sum_range_succ',pairs]
  have zero : g 0=0 := by simp [g,layer_zero]
  rw [zero,add_zero]
  apply sum_congr rfl; intro j _
  cases b <;> simp [g,show (2*j+1)%2=1 by omega,show (2*j+2)%2=0 by omega]

private theorem sum_tiers {ps z D} (dom : Domain ps z D) (b : Bool)
    (u v : ℕ→ℝ) (L A : ℝ) (hu : HasSum u L) (hv : HasSum v A)
    (up : ∀ j, 0≤u j) (vp : ∀ j, 0≤v j)
    (term : ∀ j, layer D ps (2*j+(if b then 1 else 2)) <
      density t ps*(u j+(eps:ℝ)*v j*damping (Real.log D/Real.log z))) :
    layerSum D ps b < density t ps*(L+(eps:ℝ)*A*damping (Real.log D/Real.log z)) := by
  let R:=range (ps.length+1)
  let s:=Real.log D/Real.log z
  obtain ⟨den,s1,_⟩:=domain_pos dom
  have positive : 0<s := zero_lt_one.trans_le s1
  have dam : 0≤damping s := by dsimp [damping]; positivity
  have ep : (0:ℝ)≤(eps:ℝ) := by norm_num [eps]
  have nu := (hu.summable.sum_le_tsum R (fun j _ => up j)).trans_eq hu.tsum_eq
  have nv := (hv.summable.sum_le_tsum R (fun j _ => vp j)).trans_eq hv.tsum_eq
  rw [layerSum_pairs]
  apply lt_of_lt_of_le (sum_lt_sum_of_nonempty (s:=R) (show R.Nonempty from ⟨0,mem_range.mpr (Nat.succ_pos _)⟩) (fun j _ => term j))
  rw [←mul_sum,sum_add_distrib,←sum_mul,←mul_sum]
  exact mul_le_mul_of_nonneg_left (add_le_add nu (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left nv ep) dam)) den.le

/-- Sum the two parities of any sequence of majorants with known sums.
All discrete layers use the original finite prime list from the sieve domain. -/
theorem raw_of_layer_sums {F f : ℝ→ℝ} {fn : ℕ→ℝ→ℝ} (models : LayerFunctions F f fn)
    {T : ℕ→ℝ} (tp : ∀j,0≤T j) {co ce : ℝ}
    (odd : HasSum (fun j=>T (2*j)) co) (even : HasSum (fun j=>T (2*j+1)) ce)
    (layers : ∀ {ps z D}, Domain ps z D → ∀ j, let s:=Real.log D/Real.log z
      ((j+1)%2=0 → 2≤s) → layer D ps (j+1) < density t ps*(fn (j+1) s+(eps:ℝ)*T j*damping s)) :
    RawBJS F f co ce := by
  have ec : (eps:ℝ)=0.00012 := by norm_num [eps]
  constructor
  · intro ps z D dom
    let s:=Real.log D/Real.log z
    obtain ⟨den,s1,_⟩:=domain_pos dom
    have terms (j : ℕ) : layer D ps (2*j+1) <
        density t ps*(fn (2*j+1) s+(eps:ℝ)*T (2*j)*damping s) := by
      exact layers dom (2*j) (by omega)
    have bound:=sum_tiers dom true (fun j=>fn (2*j+1) s) _ (F s-1) co (models.odd s s1)
      odd (fun j=> models.nonnegative _ s (by omega) s1 (by omega)) (fun j=>tp (2*j)) terms
    change mass D ps true < density t ps*(F s+0.00012*co*(Real.exp 2*h7 s))
    rw [mass,expansion _ _ dom.ordered,damping_eq_h7 s1]
    change density t ps+1*layerSum D ps true < _
    rw [one_mul,ec] at *; linarith only [bound]
  · intro ps z D dom
    dsimp only
    intro s2
    let s:=Real.log D/Real.log z
    obtain ⟨den,s1,_⟩:=domain_pos dom
    have terms (j : ℕ) : layer D ps (2*j+2) <
        density t ps*(fn (2*j+2) s+(eps:ℝ)*T (2*j+1)*damping s) := by
      exact layers dom (2*j+1) (fun _=>s2)
    have bound:=sum_tiers dom false (fun j=>fn (2*j+2) s) _ (1-f s) ce (models.even s s2)
      even (fun j=> models.nonnegative _ s (by omega) s1 (fun _=>s2)) (fun j=>tp (2*j+1)) terms
    change density t ps*(f s-0.00012*ce*(Real.exp 2*h7 s)) < mass D ps false
    rw [mass,expansion _ _ dom.ordered,damping_eq_h7 s1]
    change _ < density t ps+(-1)*layerSum D ps false
    rw [ec] at bound; linarith only [bound]

/-- Proposition 13 with the corrected, convergent coefficients from (31). -/
theorem raw_of_higher_layers {F f : ℝ→ℝ} {fn : ℕ→ℝ→ℝ} (models : LayerFunctions F f fn)
    (analytic : HigherLayers fn) : RawBJS F f oddLoss evenLoss := by
  obtain ⟨odd,even⟩ := repaired_summable true
  apply raw_of_layer_sums models (tau_pos (by norm_num [eps]) (gamma_pos true)) odd.hasSum even.hasSum
  intro ps z D dom j
  dsimp only; intro par
  cases j with
  | zero =>
    obtain ⟨_,s1,_⟩:=domain_pos dom
    simpa only [Nat.zero_add,models.first _ s1] using bound_first dom
  | succ j => exact analytic dom (j+2) (by omega) par

end
end LegendreP2.NestedBJS
