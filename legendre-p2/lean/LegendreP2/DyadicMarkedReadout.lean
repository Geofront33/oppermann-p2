module

public import LegendreP2.DyadicMarkedMethods
public import LegendreP2.DyadicMarkedPartition
public import LegendreP2.DyadicBlockMarkCover
public import LegendreP2.DyadicScale

@[expose] public section

namespace LegendreP2.DyadicBlockMachine
open Finset Real Rosser BlockSieve TentFourier
noncomputable section

theorem Method.bound_antitone {i r : ℕ} (m : Method i r) {h x y ρ : ℝ}
    (x0 : 0<x) (xy : x≤y) (rho : 0≤ρ) : m.bound h y ρ ≤ m.bound h x ρ := by
  cases m <;> try exact le_rfl
  unfold Method.bound
  have frac : (2:ℝ)^(i+r)/y≤(2:ℝ)^(i+r)/x := by gcongr
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by unfold primeFraction;positivity) rho)
  exact min_le_min frac (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (by positivity) (x0.trans_le xy).le) frac 2) (by norm_num))

/-- A local witness consists of one sieve level and a choice of analytic
bound for each bin of actual moduli at that level. -/
structure MarkChoice (i : ℕ) where
  level : ℕ
  modulusBits : ℕ
  weightCap : ℝ
  massCap : ℝ
  modelCap : ℝ
  density : ℕ → ℝ
  method : (r : ℕ) → Method i r

def MarkChoice.cost {i : ℕ} (a : MarkChoice i) (z : ℕ) (h : ℝ) : ℝ :=
  a.massCap*a.modelCap + a.weightCap*(124*z/400)*
    ∑r∈range (a.modulusBits-2),(a.method r).bound h (pow2 (h/2)) (a.density r)

def markWeight (Y p : ℕ) : ℝ := max 0 ((Y:ℝ)-DoubleMark.score p)/Y

structure MarkChoice.Valid {i : ℕ} (a : MarkChoice i) (ss : List SieveStep) (z Y lo hi : ℕ) : Prop where
  bits : 3≤a.modulusBits
  top : a.level≤4*a.modulusBits
  weight_nonneg : 0≤a.weightCap
  weight : ∀p∈prefixPrimes hi \ prefixPrimes lo,|markWeight Y p|≤a.weightCap
  mass : ∑p∈prefixPrimes hi \ prefixPrimes lo,markWeight Y p/p≤a.massCap
  model : (evaluate (fun s=>(s.prime:ℝ)⁻¹) ss).upper a.level ≤ V (prefixPrimes z)*a.modelCap
  model_nonneg : 0≤a.modelCap
  support : ∀r<a.modulusBits-2,∑d∈modulusBox ss a.level r,|modulusSign d|≤a.density r*(2:ℝ)^r
  inputs : ∀r<a.modulusBits-2,(a.method r).input

theorem local_candidate (theta : DyadicPrimeMass.Theta4) {C : ℝ} (d : Cutpoints.Dusart56 C)
    {n i z Y lo hi : ℕ} {h : ℝ} (big : 1000≤n) (hz : 100≤z) (cut : 26≤(0.69:ℝ)*i)
    (l : 4*i≤lo) (u : hi≤4*(i+1)) (height : pow2 (h/2)≤windowScale n)
    (ss : List SieveStep) (ord : ss.Pairwise (fun a b=>b.prime<a.prime ∧ b.score≤a.score))
    (pr : ∀s∈ss,s.prime.Prime) (score : ∀s∈ss,s.prime^4≤2^s.score)
    (nd : (ss.map SieveStep.prime).Nodup) (set : (ss.map SieveStep.prime).toFinset=prefixPrimes z)
    (a : MarkChoice i) (ok : a.Valid ss z Y lo hi) :
    markRange n z Y lo hi ≤ a.cost z h*(n*V (prefixPrimes z)) := by
  let P := prefixPrimes hi \ prefixPrimes lo
  let cost := fun r => (a.method r).bound h (pow2 (h/2)) (a.density r)
  let norm := (n:ℝ)*V (prefixPrimes z)
  have hn : 0<n := by omega
  have sp : 0<windowScale n := by unfold windowScale;positivity
  have vp := V_pos (B:=prefixPrimes z) (fun p hp=>(mem_prefix.mp hp).1)
  have scale : windowScale n≤(124*z/400)*norm := DyadicScale.square_root d big hz
  have boxes (r : ℕ) (hr : r<a.modulusBits-2) :
      |rectangle n P (modulusBox ss a.level r) (markWeight Y) modulusSign|≤
          a.weightCap*((124*z/400)*norm)*cost r := by
    have b:=marked_method theta (by omega : 200≤n) cut l u ss (markWeight Y) ok.weight_nonneg
      ok.weight (ok.support r hr) height (a.method r) (ok.inputs r hr)
    have rho : 0≤a.density r := nonneg_of_mul_nonneg_left
      ((sum_nonneg (fun _ _=>abs_nonneg _)).trans (ok.support r hr)) (by positivity : 0<(2:ℝ)^r)
    have mono := (a.method r).bound_antitone (h:=h) (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _) height rho
    have bx:=b.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mono sp.le) ok.weight_nonneg)
    by_cases zero : a.weightCap=0
    · simpa [zero] using bx
    have cn : 0≤cost r := by
      exact nonneg_of_mul_nonneg_right
        (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans bx) (ok.weight_nonneg.lt_of_ne (Ne.symm zero))) sp
    exact bx.trans ((mul_assoc ..).symm.le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left scale ok.weight_nonneg) cn))
  have sum0 : 0 ≤ ∑p∈P,markWeight Y p/p := sum_nonneg (fun p _=>by unfold markWeight;positivity)
  have main :
      ((∑p∈P,markWeight Y p/p)*n)*(evaluate (fun s=>(s.prime:ℝ)⁻¹) ss).upper a.level ≤
        a.massCap*a.modelCap*norm := calc
    _ ≤ ((∑p∈P,markWeight Y p/p)*n)*(V (prefixPrimes z)*a.modelCap) :=
      mul_le_mul_of_nonneg_left ok.model (mul_nonneg sum0 (Nat.cast_nonneg n))
    _ ≤ (a.massCap*n)*(V (prefixPrimes z)*a.modelCap) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ok.mass (Nat.cast_nonneg n)) (mul_nonneg vp.le ok.model_nonneg)
    _ = _ := by unfold norm;ring
  have b := markRange_boxes ok.bits ok.top ss ord pr score nd set _ boxes
  apply b.trans
  change ((∑p∈P,markWeight Y p/p)*n)*_+_ ≤ _
  rw [←mul_sum]
  apply (add_le_add main (le_refl _)).trans_eq
  unfold MarkChoice.cost
  change _ = (a.massCap*a.modelCap+a.weightCap*(124*z/400)*∑r∈range (a.modulusBits-2),cost r)*norm
  ring

/-- Fixed-point rounding and row aggregation share a single normalization. -/
theorem whole_candidate_cost {n z Y : ℕ} (hY : z≤Y) (fee : ℕ→ℕ)
    (bound : ℕ→ℝ)
    (localBound : ∀ i∈Ico (z/4) ((Y+3)/4), markRange n z Y (max z (4*i)) (min Y (4*i+4))
      ≤ bound i*((n:ℝ)*V (prefixPrimes z)))
    (rounding : ∀i∈Ico (z/4) ((Y+3)/4),(S:ℝ)*bound i≤fee i) :
    (S:ℝ)*markRange n z Y z Y≤((∑i∈Ico (z/4) ((Y+3)/4),fee i):ℕ)*((n:ℝ)*V (prefixPrimes z)) := by
  apply whole_mark_bound hY
  intro i lo hi
  have hm := mem_Ico.mpr ⟨lo,hi⟩
  have v:=V_pos (B:=prefixPrimes z) (fun p hp=>(mem_prefix.mp hp).1)
  exact (mul_le_mul_of_nonneg_left (localBound i hm) (Nat.cast_nonneg S)).trans
    ((mul_assoc ..).symm.le.trans (mul_le_mul_of_nonneg_right (rounding i hm) (mul_nonneg (Nat.cast_nonneg n) v.le)))

end
end LegendreP2.DyadicBlockMachine
