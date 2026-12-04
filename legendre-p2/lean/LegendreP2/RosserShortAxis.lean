module

public import LegendreP2.Rosser
public import LegendreP2.DyadicSmooth

@[expose] public section

namespace LegendreP2.Rosser
open Finset Real
noncomputable section

/-- Each list is the set of distinct primes in one term of the actual
upper or lower polynomial. The sign is determined by its length. -/
def monomials : List SieveStep → Bool → ℕ → List (List ℕ)
  | [], _, _ => [[]]
  | s::ss, true, j =>
    let old := monomials ss true j
    if 3*s.score<j then old ++ (monomials ss false (j-s.score)).map (s.prime::·) else old
  | s::ss, false, j =>
    if s.clearLower j then [] else
      monomials ss false j ++ (monomials ss true (j-s.score)).map (s.prime::·)

def value (f : ℕ→ℝ) (xs : List ℕ) := (xs.map (fun p => -f p)).prod

theorem evaluate_monomials (f : ℕ→ℝ) (ss : List SieveStep) (u : Bool) (j : ℕ) :
    (if u then (evaluate (fun s => f s.prime) ss).upper j else (evaluate (fun s => f s.prime) ss).lower j)
      = ((monomials ss u j).map (value f)).sum := by
  have factor (p : ℕ) (xs : List (List ℕ)) :
      ((xs.map (p::·)).map (value f)).sum = -f p*(xs.map (value f)).sum := by
    induction xs with
    | nil => simp
    | cons z zs ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      change -f p*value f z+_ = _
      ring
  have mapped (p : ℕ) (xs : List (List ℕ)) := factor p xs
  simp only [List.map_map,neg_mul] at mapped
  induction ss generalizing j u with
  | nil => cases u <;> simp [evaluate,trivialBand,monomials,value]
  | cons s ss ih =>
    have low (k : ℕ) := ih false k
    have up (k : ℕ) := ih true k
    simp only [Bool.false_eq_true,if_false,if_true] at low up
    cases u <;> simp only [evaluate,insert,monomials,Bool.false_eq_true,if_false,if_true]
    · by_cases clear : s.clearLower j <;> simp [clear,low,up,List.map_append,List.sum_append,mapped,sub_eq_add_neg]
    · by_cases gate : 3*s.score<j <;> simp [gate,low,up,List.map_append,List.sum_append,mapped,sub_eq_add_neg]

theorem monomial_sublist {ss : List SieveStep} {u : Bool} {j : ℕ} {xs : List ℕ}
    (mem : xs∈monomials ss u j) : xs.Sublist (ss.map SieveStep.prime) := by
  induction ss generalizing xs j u with
  | nil => cases u <;> simp [monomials] at mem <;> simp [mem]
  | cons s ss ih =>
    have skip (h : xs∈monomials ss u j) := (ih h).cons s.prime
    have take (b : Bool) (h : xs∈(monomials ss b (j-s.score)).map (s.prime::·)) :
        xs.Sublist ((s::ss).map SieveStep.prime) := by
      obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp h
      exact (ih hy).cons_cons _
    cases u with
    | false =>
      by_cases clear : s.clearLower j
      · simp [monomials,clear] at mem
      · obtain h|h := List.mem_append.mp (by simpa only [monomials,clear,if_false,Bool.false_eq_true] using mem)
        · exact skip h
        · exact take _ h
    | true =>
      by_cases gate : 3*s.score<j
      · obtain h|h := List.mem_append.mp (by simpa only [monomials,gate,if_true] using mem)
        · exact skip h
        · exact take _ h
      · exact skip (by simpa [monomials,gate] using mem)

/-- Only primes passing the first upper Rosser gate can occur in an upper
monomial, even if subsequent lower gates allow larger scores locally. -/
theorem upper_support {ss : List SieveStep}
    (sorted : ss.Pairwise (fun a b => b.score≤a.score)) {j : ℕ} {xs : List ℕ}
    (mem : xs∈monomials ss true j) {p : ℕ} (used : p∈xs) :
    ∃ s∈ss,s.prime=p ∧ 3*s.score<j := by
  induction ss generalizing xs p with
  | nil => simp [monomials] at mem; simp [mem] at used
  | cons s ss ih =>
    obtain ⟨sm,sort⟩ := List.pairwise_cons.mp sorted
    have old (h : xs∈monomials ss true j) : ∃ v∈s::ss,v.prime=p ∧ 3*v.score<j := by
      obtain ⟨v,hv,e,k⟩ := ih sort h used
      exact ⟨v,List.mem_cons_of_mem _ hv,e,k⟩
    by_cases gate : 3*s.score<j
    · obtain skip|take := List.mem_append.mp (by simpa only [monomials,gate,if_true] using mem)
      · exact old skip
      · obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp take
        obtain head|tail := List.mem_cons.mp used
        · exact ⟨s,List.mem_cons_self,head.symm,gate⟩
        · obtain ⟨v,hv,eq⟩ := List.mem_map.mp ((monomial_sublist hy).subset tail)
          have le := sm v hv
          exact ⟨v,List.mem_cons_of_mem _ hv,eq,by omega⟩
    · exact old (by simpa [monomials,gate] using mem)

/-- The support condition used in the smooth short-axis estimates. Every
upper monomial gives a squarefree modulus and all of its prime factors
are bounded by both the ordinary cutoff and the first Rosser score. -/
theorem upper_modulus {ss : List SieveStep}
    (sorted : ss.Pairwise (fun a b => b.score≤a.score))
    (distinct : (ss.map SieveStep.prime).Nodup)
    (primes : ∀s∈ss,s.prime.Prime) {z : ℝ}
    (below : ∀s∈ss,(s.prime:ℝ)≤z)
    (score : ∀s∈ss,(s.prime:ℝ)≤(2:ℝ)^((s.score:ℝ)/4))
    {j : ℕ} {xs : List ℕ} (hm : xs∈monomials ss true j) :
    Squarefree xs.prod ∧ ∀p∈xs.prod.primeFactors, (p:ℝ)≤min z ((2:ℝ)^((j:ℝ)/12)) := by
  have sub := monomial_sublist hm
  have nd := sub.nodup distinct
  have prime (p : ℕ) (hp : p∈xs.toFinset) : p.Prime := by
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp (sub.subset (List.mem_toFinset.mp hp))
    exact eq ▸ primes q hq
  have prod : ∏ p∈xs.toFinset,p=xs.prod := by simpa using List.prod_toFinset id nd
  have sq : Squarefree (∏ p∈xs.toFinset,p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq ne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (prime p hp) (prime q hq)).mpr ne)
    · exact fun p hp => (Nat.Prime.prime (prime p hp)).squarefree
  refine ⟨prod ▸ sq,?_⟩
  intro p hp
  rw [←prod,Nat.primeFactors_prod prime] at hp
  obtain ⟨s,hs,eq,gate⟩ := upper_support sorted hm (List.mem_toFinset.mp hp)
  have lt : (3:ℝ)*s.score<j := by exact_mod_cast gate
  refine le_min (eq ▸ below s hs) (eq ▸ (score s hs).trans ?_)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [lt]

end
end LegendreP2.Rosser
