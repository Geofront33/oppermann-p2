module

public import LegendreP2.NestedCountBridge
public import LegendreP2.NestedModelChoices

@[expose] public section

namespace LegendreP2.NestedSupportCount
open Finset NestedAssembly NestedWeights
open scoped Classical BigOperators
noncomputable section

attribute [local irreducible] lists choices weighted

private def branch (q : ℕ) (b : Bool) (s : ℕ) (T : Finset ℕ) : Finset (List ℕ) :=
  if room b s (q+1) T.card then (lists q (next b T.card) (s+T.card*(q+1))).image
      (fun zs => T.sort (· ≥ ·) ++ zs) else ∅

private theorem identifies_bucket {q : ℕ} {b : Bool} {s : ℕ} {T : Finset ℕ} {xs : List ℕ}
    (subset : T ⊆ CompletePrimes.bucket (q+1)) (mem : xs∈branch q b s T) :
    xs.toFinset.filter (fun p => score p=q+1)=T := by
  unfold branch at mem
  split_ifs at mem with h
  · obtain ⟨zs,hz,rfl⟩ := mem_image.mp mem
    have cap := (lists_sound _ _ _ _ hz).2.1
    ext p
    simp only [mem_filter,List.mem_toFinset,List.mem_append,mem_sort]
    constructor
    · rintro ⟨hp,c⟩
      rcases hp with a|a
      · exact a
      · have d := (cap p a).1; omega
    · intro a
      exact ⟨Or.inl a,((CompletePrimes.bucket_spec _ _).mp (subset a)).2.2⟩
  · exact (notMem_empty _ mem).elim

/-- A disjoint change of variables for any additive weight. The selected set
in the top bucket is recovered uniquely by filtering the output list. -/
theorem lists_sum {M : Type*} [AddCommMonoid M] (f : List ℕ → M) (q : ℕ) (b : Bool) (s : ℕ) :
    ∑ xs ∈ lists (q+1) b s, f xs = ∑ T ∈ (CompletePrimes.bucket (q+1)).powerset,
      if room b s (q+1) T.card then
        ∑ zs ∈ lists q (next b T.card) (s+T.card*(q+1)), f (T.sort (· ≥ ·) ++ zs) else 0 := by
  rw [lists]
  change ∑ xs ∈ (CompletePrimes.bucket (q+1)).powerset.biUnion (branch q b s), f xs = _
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro T _
    unfold branch
    split_ifs with h
    · apply sum_image
      intro x _ y _ hxy
      exact List.append_cancel_left hxy
    · simp
  · intro T ht U hu ne
    apply disjoint_left.mpr
    intro xs xt xu
    exact ne ((identifies_bucket (mem_powerset.mp ht) xt).symm.trans (identifies_bucket (mem_powerset.mp hu) xu))

theorem lists_card_eq (q : ℕ) (b : Bool) (s : ℕ) : (lists q b s).card=choices q b s := by
  induction q generalizing b s with
  | zero => simp [lists,choices]
  | succ q ih =>
    have h := lists_sum (fun _ => (1:ℕ)) q b s
    simpa only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one,ih,choices] using h

theorem actual_card_eq {n : ℕ} (hl : 8900≤NestedConclusion.L n) (b : Bool) :
    (smallSupport n b).card=choices 87 b 0 := by
  rw [actual_eq hl,lists_card_eq]

private theorem next_add (e : Bool) (i j : ℕ) : next e (i+j)=next (next e i) j := by
  cases e <;> unfold next <;> split_ifs <;> simp_all <;> omega

def mass (e : Bool) (xs : List ℕ) : ℝ :=
  if next e xs.length=false then (xs.map NestedDivisors.reciprocal).prod else 0

private theorem mass_append (e : Bool) (T : Finset ℕ) (xs : List ℕ) :
    mass e (T.sort (· ≥ ·) ++ xs) = (∏ p ∈ T,(p:ℝ)⁻¹)*mass (next e T.card) xs := by
  rw [mass,mass,List.length_append,length_sort,next_add]
  split_ifs
  · rw [List.map_append,List.prod_append,←List.prod_toFinset _ (sort_nodup ..),sort_toFinset]
    rfl
  · simp

/-- Each state in the positive weighted recursion is the reciprocal sum of
exactly those lists having the prescribed remaining parity. -/
theorem weighted_eq_mass (q : ℕ) (b e : Bool) (s : ℕ) :
    weighted q b e s = ∑ xs ∈ lists q b s, mass e xs := by
  induction q generalizing b e s with
  | zero => cases e <;> simp [weighted,lists,mass,next]
  | succ q ih =>
    rw [weighted,lists_sum]
    apply sum_congr rfl
    intro T _
    split_ifs
    · rw [ih,Finset.mul_sum]
      exact sum_congr rfl (fun xs _ => (mass_append ..).symm)
    · rfl

private theorem mass_cons (e : Bool) (p : ℕ) (xs : List ℕ) :
    mass e (p::xs) = NestedDivisors.reciprocal p * mass (!e) xs := by
  simp only [mass,List.length_cons,next_succ,List.map_cons,List.prod_cons]
  split_ifs <;> simp

private theorem signed_mass (xs : List ℕ) :
    (xs.map (fun p => -NestedDivisors.reciprocal p)).prod=mass false xs-mass true xs := by
  induction xs with
  | nil => simp [mass,next]
  | cons p xs ih =>
    simp only [List.map_cons,List.prod_cons,ih,mass_cons,Bool.not_false,Bool.not_true]
    ring

/-- The two positive weighted DPs yield the actual signed small sieve mean. -/
theorem small_total_eq_weighted {n : ℕ} (hl : 8900≤NestedConclusion.L n) (b : Bool) :
    sw n NestedDivisors.reciprocal b=weighted 87 b false 0-weighted 87 b true 0 := by
  have nd : (small n).Nodup := sort_nodup ..
  rw [sw,NestedDivisors.total_eq _ _ _ _ _ nd,weighted_eq_mass,weighted_eq_mass,
    ←Finset.sum_sub_distrib,←actual_eq hl,smallSupport,Finset.sum_filter]
  apply sum_congr rfl
  intro xs _
  simp only [coefficient]
  split_ifs <;> simp [signed_mass]

end
end LegendreP2.NestedSupportCount
