module

public import LegendreP2.NestedFirstFailure

@[expose] public section

namespace LegendreP2.NestedFirstFailure
open Finset
open scoped Classical
noncomputable section

private def oneSum (D : ℝ) (ps : List ℕ) := (ps.map fun (p:ℕ) => if (p:ℝ)^3<D then 0 else
  NestedDivisors.reciprocal p*density NestedDivisors.reciprocal (ps.filter (· < p))).sum

private theorem layer_one_sum (D : ℝ) (ps : List ℕ) (nd : ps.Nodup) : layer D ps 1=oneSum D ps := by
  have single : (NestedDivisors.terms ps).filter (fun xs => xs.length=1) = ps.toFinset.image (fun p => [p]) := by
    ext xs
    simp only [mem_filter,NestedDivisors.terms,List.mem_toFinset,List.mem_sublists',List.length_eq_one_iff,mem_image]
    constructor
    · rintro ⟨sub,p,rfl⟩; exact ⟨p,List.singleton_sublist.mp sub,rfl⟩
    · rintro ⟨p,h,rfl⟩; exact ⟨List.singleton_sublist.mpr h,p,rfl⟩
  unfold layer oneSum
  simp_rw [ite_and]
  rw [←Finset.sum_filter,single,Finset.sum_image,←List.sum_toFinset _ nd]
  · apply sum_congr rfl
    intro p _
    by_cases h : (p:ℝ)^3<D <;> simp [first,h]
  · intro x _ y _ h; simpa using h

private theorem oneSum_density (D : ℝ) (ps : List ℕ) (ord : ps.Pairwise (· > ·)) :
    oneSum D ps=density NestedDivisors.reciprocal (ps.filter (fun p => (p:ℝ)^3<D))-density NestedDivisors.reciprocal ps := by
  induction ps with
  | nil => simp [oneSum,density]
  | cons p ps ih =>
    have ⟨head,tail⟩ := List.pairwise_cons.mp ord
    have exactCut : ps.filter (· < p)=ps := List.filter_eq_self.mpr (fun q h => by simpa using head q h)
    have cut (q : ℕ) (h : q∈ps) : (p::ps).filter (· < q)=ps.filter (· < q) := by simp [(head q h).asymm]
    have rest : (ps.map fun (q:ℕ) => if (q:ℝ)^3<D then 0 else NestedDivisors.reciprocal q*
        density NestedDivisors.reciprocal ((p::ps).filter (· < q))).sum =oneSum D ps := by
      unfold oneSum; congr 1; exact List.map_congr_left (fun q h => by rw [cut q h])
    have first : (p::ps).filter (· < p)=ps := by simp [exactCut]
    rw [oneSum,List.map_cons,List.sum_cons,rest,ih tail,first]
    change _=_-(1-NestedDivisors.reciprocal p)*density NestedDivisors.reciprocal ps
    by_cases h : (p:ℝ)^3<D
    · have every : ps.filter (fun (q:ℕ) => (q:ℝ)^3<D)=ps := List.filter_eq_self.mpr (fun q hq => by
        have hqp : (q:ℝ) ≤ p := by exact_mod_cast (head q hq).le
        simpa using (pow_le_pow_left₀ (Nat.cast_nonneg q) hqp 3).trans_lt h)
      rw [if_pos h,List.filter_cons_of_pos (by simpa using h),every]
      simp [density]
    · rw [if_neg h,List.filter_cons_of_neg (by simpa using h)]
      ring

/-- The exact initial layer of the BJS induction, including a prime at
D^(1/3), is the difference of the two Euler products. -/
theorem layer_one (D : ℝ) (ps : List ℕ) (ord : ps.Pairwise (· > ·)) :
    layer D ps 1=density NestedDivisors.reciprocal (ps.filter fun p => (p:ℝ)^3<D)-density NestedDivisors.reciprocal ps :=
  (layer_one_sum D ps ord.nodup).trans (oneSum_density D ps ord)

private theorem density_pos {ps : List ℕ} (prime : ∀ p∈ps, p.Prime) : 0<density NestedDivisors.reciprocal ps := by
  apply List.prod_pos
  intro x h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (prime p hp).one_lt))

/-- The first-layer estimate in BJS Lemma 11 for 1≤s≤3, from its
Euler-product hypothesis alone. -/
theorem layer_one_ratio {D z K : ℝ} {ps : List ℕ} (ord : ps.Pairwise (· > ·)) (prime : ∀ p∈ps, p.Prime)
    (hd : 1<D) (hz : 1<z)
    (product_bound : density NestedDivisors.reciprocal (ps.filter fun p => (p:ℝ)^3<D)/density NestedDivisors.reciprocal ps ≤
      K*Real.log z/(Real.log D/3)) :
    layer D ps 1 / density NestedDivisors.reciprocal ps ≤ 3*K/(Real.log D/Real.log z)-1 := by
  rw [layer_one D ps ord,sub_div,div_self (density_pos prime).ne']
  have ld := Real.log_pos hd
  have lz := Real.log_pos hz
  have r : K*Real.log z/(Real.log D/3) = 3*K/(Real.log D/Real.log z) := by field_simp
  linarith

/-- The Euler products before and after removing a final interval of primes. -/
theorem density_ratio {ps : List ℕ} (nd : ps.Nodup) (prime : ∀ p∈ps, p.Prime) (keep : ℕ → Prop) [DecidablePred keep] :
    density NestedDivisors.reciprocal (ps.filter (fun p => decide (keep p)))/density NestedDivisors.reciprocal ps =
      (BlockSieve.V (ps.toFinset.filter (fun p => ¬keep p)))⁻¹ := by
  have f : (ps.filter (fun p => decide (keep p))).toFinset=ps.toFinset.filter keep := by ext p; simp
  have dis := Finset.prod_filter_mul_prod_filter_not ps.toFinset keep (fun p => 1-(p:ℝ)⁻¹)
  have lower : 0<BlockSieve.V (ps.toFinset.filter keep) := BlockSieve.V_pos (fun p h => prime p (List.mem_toFinset.mp (mem_filter.mp h).1))
  have upper : 0<BlockSieve.V (ps.toFinset.filter (fun p => ¬keep p)) := BlockSieve.V_pos (fun p h => prime p (List.mem_toFinset.mp (mem_filter.mp h).1))
  unfold density
  rw [←List.prod_toFinset _ (nd.filter _),←List.prod_toFinset _ nd,f]
  change BlockSieve.V (ps.toFinset.filter keep)/BlockSieve.V ps.toFinset= _
  have prod : BlockSieve.V (ps.toFinset.filter keep) * BlockSieve.V (ps.toFinset.filter (fun p => ¬keep p))=BlockSieve.V ps.toFinset := dis
  rw [←prod]; field_simp

/-- The n=1 estimate from Dusart 5.6, with no assumed sieve-layer bound.
Here the level is a³ and a prime equal to a belongs to the stopped layer. -/
theorem first_layer_of_dusart {C a z : ℝ} (hd : Cutpoints.Dusart56 C) {ps : List ℕ} (ord : ps.Pairwise (· > ·))
    (prime : ∀ p∈ps, p.Prime ∧ Real.exp 15≤(p:ℝ) ∧ (p:ℝ)<z) (ha : 1<a) (haz : a<z) :
    layer (a^3) ps 1 / density NestedDivisors.reciprocal ps < 1.0001199*Real.log z/Real.log a-1 := by
  let keep := fun (p : ℕ) => (p:ℝ)^3<a^3
  have bounding := MertensProduct.bjs_hypothesis hd (ps.toFinset.filter (fun p => ¬keep p)) ha haz (fun p hp => by
    obtain ⟨hm,fail⟩ := mem_filter.mp hp
    obtain ⟨pr,lo,hi⟩ := prime p (List.mem_toFinset.mp hm)
    refine ⟨pr,lo,le_of_not_gt (fun h => fail ?_),hi⟩
    exact pow_lt_pow_left₀ h (Nat.cast_nonneg _) (by decide))
  have pos := density_pos (fun p h => (prime p h).1)
  rw [layer_one _ _ ord,sub_div,div_self pos.ne',density_ratio ord.nodup (fun p h => (prime p h).1) keep]
  exact sub_lt_sub_right bounding 1

end
end LegendreP2.NestedFirstFailure
