module

public import LegendreP2.NestedFirstLayer

@[expose] public section

namespace LegendreP2.NestedFirstFailure
open Finset
open scoped Classical
noncomputable section

private abbrev test (D : ℝ) (a p : ℕ) := (a:ℝ)*p^3<D
private abbrev start (k : ℕ) := decide (k%2=1)
private abbrev recp := NestedDivisors.reciprocal

private theorem rescale {p : ℕ} (hp : 0<p) (D : ℝ) (a : ℕ) (b : Bool) (xs : List ℕ) :
    first (· * ·) (test D) (p*a) b xs ↔ first (· * ·) (test (D/p)) a b xs := by
  induction xs generalizing a b with
  | nil => rfl
  | cons q qs ih =>
    have scalar : test D (p*a) q ↔ test (D/p) a q := by
      unfold test; rw [lt_div_iff₀ (by exact_mod_cast hp : 0<(p:ℝ)),Nat.cast_mul]; ring_nf
    rw [first,first]
    split_ifs
    · exact and_congr_right (fun _ => not_congr scalar)
    · rw [Nat.mul_assoc,ih]; tauto

private def atom (D : ℝ) (V : ℕ → ℝ) (k : ℕ) (xs : List ℕ) :=
  if xs.length=k ∧ first (· * ·) (test D) 1 (start k) xs then (xs.map recp).prod*V (xs.getLastD 0) else 0

private def series (D : ℝ) (V : ℕ → ℝ) (k : ℕ) (ps : List ℕ) := (ps.sublists'.map (atom D V k)).sum

private theorem atom_prefix (D : ℝ) (V : ℕ → ℝ) (p k : ℕ) (hp : 0<p) (hk : 0<k) (xs : List ℕ) :
    atom D V (k+1) (p::xs) = if start (k+1)=true → (p:ℝ)^3<D then recp p*atom (D/p) V k xs else 0 := by
  cases xs with
  | nil => simp [atom,first,show k≠0 by omega]
  | cons q qs =>
    have toggle : (!(start (k+1)))=start k := by
      by_cases even : k%2=0
      · simp [start,show (k+1)%2=1 by omega,show k%2≠1 by omega]
      · simp [start,show (k+1)%2≠1 by omega,show k%2=1 by omega]
    have step := rescale hp D 1 (!start (k+1)) (q::qs)
    rw [Nat.mul_one,toggle] at step
    have last : (p::q::qs).getLastD 0=(q::qs).getLastD 0 := by cases qs <;> rfl
    unfold atom
    rw [first]
    simp only [List.cons_ne_nil,if_false,List.length_cons,Nat.add_right_cancel_iff,List.map_cons,List.prod_cons,last]
    simp only [test,Nat.cast_one,one_mul] at step ⊢
    rw [toggle,step]
    split_ifs <;> simp_all [mul_assoc]

private theorem series_cons (D : ℝ) (V : ℕ → ℝ) (p k : ℕ) (hp : 0<p) (hk : 0<k) (ps : List ℕ) :
    series D V (k+1) (p::ps)=series D V (k+1) ps+
      (if start (k+1)=true → (p:ℝ)^3<D then recp p*series (D/p) V k ps else 0) := by
  simp only [series,List.sublists'_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def,atom_prefix _ _ _ _ hp hk]
  split_ifs <;> simp [List.sum_map_mul_left]

private theorem series_congr (D : ℝ) (V W : ℕ → ℝ) (k : ℕ) (ps : List ℕ) (eqv : ∀ q∈ps,V q=W q) :
    series D V k ps=series D W k ps := by
  unfold series; congr 1; apply List.map_congr_left
  intro xs hx
  have sub := List.mem_sublists'.mp hx
  cases xs with
  | nil => simp [atom,first]
  | cons q qs =>
    unfold atom; rw [eqv _ (sub.subset (by rw [List.getLastD_cons]; exact List.getLastD_mem_cons))]

private theorem as_series (D : ℝ) (ps : List ℕ) (nd : ps.Nodup) (k : ℕ) :
    layer D ps k=series D (fun p => density recp (ps.filter (· < p))) k ps :=
  List.sum_toFinset _ (List.nodup_sublists'.mpr nd)

/-- Add the largest prime to the set in BJS (28). A positive layer k+1
splits into tuples omitting p and tuples beginning with p. The child
level is divided by p; the upper initial cubic test is strict. -/
theorem layer_cons (D : ℝ) (p k : ℕ) (hp : 0<p) (hk : 0<k) (ps : List ℕ)
    (ord : (p::ps).Pairwise (· > ·)) :
    layer D (p::ps) (k+1) = layer D ps (k+1) +
      (if decide ((k+1)%2=1)=true → (p:ℝ)^3<D then NestedDivisors.reciprocal p*layer (D/p) ps k else 0) := by
  have o := List.pairwise_cons.mp ord
  rw [as_series D _ ord.nodup,series_cons D _ p k hp hk]
  have cut (q : ℕ) (hq : q∈ps) : (p::ps).filter (· < q)=ps.filter (· < q) := by simp [(o.1 q hq).asymm]
  have eqn (D' : ℝ) (j : ℕ) : series D' (fun q => density recp ((p::ps).filter (· < q))) j ps=layer D' ps j := by
    rw [as_series D' ps o.2.nodup]; exact series_congr _ _ _ _ _ (fun q h => by rw [cut q h])
  rw [eqn D (k+1),eqn (D/p) k]

/-- The finite prime-by-prime form of the higher-layer recursion, ready
for a Stieltjes estimate using the ordinary prime Euler product. -/
theorem layer_recurrence (D : ℝ) (ps : List ℕ) (k : ℕ) (hk : 0<k) (ord : ps.Pairwise (· > ·))
    (positive : ∀ p∈ps, 0<p) :
    layer D ps (k+1)=∑ p ∈ ps.toFinset, if decide ((k+1)%2=1)=true → (p:ℝ)^3<D then
        NestedDivisors.reciprocal p*layer (D/p) (ps.filter (· < p)) k else 0 := by
  induction ps with
  | nil => simp [layer,NestedDivisors.terms]
  | cons p ps ih =>
    have ⟨head,tail⟩ := List.pairwise_cons.mp ord
    have hp := positive p List.mem_cons_self
    have cut (q : ℕ) (hq : q∈ps) : (p::ps).filter (· < q)=ps.filter (· < q) := by simp [(head q hq).asymm]
    have first : (p::ps).filter (· < p)=ps := by
      have h : ps.filter (· < p)=ps := List.filter_eq_self.mpr (fun q h => by simpa using head q h)
      simp [h]
    rw [layer_cons D p k hp hk _ ord,ih tail (fun q h => positive q (List.mem_cons_of_mem _ h)),
      List.toFinset_cons,Finset.sum_insert (by simpa using (List.nodup_cons.mp ord.nodup).1),first,add_comm]
    congr 1; exact sum_congr rfl (fun q h => by rw [cut q (List.mem_toFinset.mp h)])

end
end LegendreP2.NestedFirstFailure
