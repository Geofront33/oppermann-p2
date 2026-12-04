module

public import LegendreP2.NestedLocal

@[expose] public section

namespace LegendreP2.NestedFirstFailure
open Finset NestedWeights NestedAssembly
open scoped Classical
noncomputable section

variable {σ : Type*}

def density (t : ℕ → ℝ) (xs : List ℕ) := (xs.map fun p => 1-t p).prod

/-- For a selected prime prefix, stop precisely at its first failed test.
`V p` is the full density of the primes strictly below the final prime. -/
def miss (step : σ → ℕ → σ) (test : σ → ℕ → Prop) (t V : ℕ → ℝ) (s : σ) (b : Bool) : List ℕ → ℝ
  | [] => 0
  | p::xs => if b=true → test s p then t p * miss step test t V (step s p) (!b) xs
             else if xs=[] then t p * V p else 0

def failures (step : σ → ℕ → σ) (test : σ → ℕ → Prop) (t V : ℕ → ℝ) (s : σ) (b : Bool) (ps : List ℕ) :=
  (ps.sublists'.map (miss step test t V s b)).sum

private theorem failures_cons (step : σ → ℕ → σ) (test : σ → ℕ → Prop) (t V : ℕ → ℝ) (s : σ)
    (b : Bool) (p : ℕ) (ps : List ℕ) (nd : ps.Nodup) :
    failures step test t V s b (p::ps) = failures step test t V s b ps +
      t p * (if b=true → test s p then failures step test t V (step s p) (!b) ps else V p) := by
  simp only [failures,List.sublists'_cons,List.map_append,List.sum_append,List.map_map]
  congr 1
  by_cases bound : b=true → test s p
  · simp only [if_pos bound,Function.comp_def,miss,List.sum_map_mul_left]
  · simp only [if_neg bound,Function.comp_def,miss]
    rw [←List.sum_toFinset _ (List.nodup_sublists'.mpr nd)]
    simp [List.mem_sublists']

private def consistent (t V : ℕ → ℝ) (ps : List ℕ) := ∀ pre p rs, ps=pre++p::rs → V p=density t rs

private theorem total_failures (step : σ → ℕ → σ) (test : σ → ℕ → Prop) (t V : ℕ → ℝ) (s : σ)
    (b : Bool) (ps : List ℕ) (nd : ps.Nodup) (correct : consistent t V ps) :
    total step test t s b ps = density t ps + (if b then 1 else -1)*failures step test t V s b ps := by
  induction ps generalizing s b with
  | nil => simp [total,coefficient,accepted,density,failures,miss]
  | cons p ps ih =>
    have hV := correct [] p ps rfl
    have hV' : consistent t V ps := fun pre q rs h => correct (p::pre) q rs (by simp [h])
    have nd' := nd.of_cons
    rw [cons_eq,failures_cons _ _ _ _ _ _ _ _ nd',ih _ _ nd' hV',hV]
    change _ = (1-t p)*density t ps+_
    cases b <;> simp only [Bool.false_eq_true,false_implies,if_true,Bool.not_false,Bool.not_true,true_implies,
      Bool.false_eq_true,reduceIte,ih _ _ nd' hV'] <;> (try split_ifs) <;> ring

/-- The explicit first-failure predicate of BJS (28), written with the
cubic test on the modulus of the preceding selected primes. -/
def first (step : σ → ℕ → σ) (test : σ → ℕ → Prop) (s : σ) (b : Bool) : List ℕ → Prop
  | [] => False
  | p::xs => if xs=[] then b=true ∧ ¬test s p
             else (b=true → test s p) ∧ first step test (step s p) (!b) xs

theorem miss_eq (step : σ → ℕ → σ) (test : σ → ℕ → Prop) (t V : ℕ → ℝ) (s : σ) (b : Bool) (xs : List ℕ) :
    miss step test t V s b xs = if first step test s b xs then (xs.map t).prod*V (xs.getLastD 0) else 0 := by
  induction xs generalizing s b with
  | nil => simp [miss,first]
  | cons p ps ih =>
    cases ps with
    | nil => cases b <;> by_cases h : test s p <;> simp [miss,first,h]
    | cons q qs =>
      rw [miss,first]
      simp only [List.cons_ne_nil,if_false,List.map_cons,List.prod_cons]
      have last : (p::q::qs).getLastD 0=(q::qs).getLastD 0 := by cases qs <;> rfl
      rw [ih,last]
      split_ifs <;> simp_all [mul_assoc]

private theorem consistent_filter (t : ℕ → ℝ) (ps : List ℕ) (ord : ps.Pairwise (· > ·)) :
    consistent t (fun p => density t (ps.filter (· < p))) ps := by
  intro pre p rs h
  subst ps
  have os := List.pairwise_append.mp ord
  have lt := (List.pairwise_cons.mp os.2.1).1
  have before : pre.filter (· < p)=[] := List.filter_eq_nil_iff.mpr (fun q hq => by
    simpa using (not_lt.mpr (os.2.2 q hq p List.mem_cons_self).le))
  have after : rs.filter (· < p)=rs := List.filter_eq_self.mpr (fun q hq => by simpa using lt q hq)
  simp [List.filter_append,before,after]

def layer (D : ℝ) (ps : List ℕ) (k : ℕ) : ℝ :=
  ∑ xs ∈ NestedDivisors.terms ps,
    if xs.length=k ∧ first (· * ·) (fun (a p : ℕ) => (a:ℝ)*p^3<D) 1 (decide (k%2=1)) xs then
      (xs.map NestedDivisors.reciprocal).prod*density NestedDivisors.reciprocal (ps.filter (· < xs.getLastD 0)) else 0

private theorem first_parity (step : σ → ℕ → σ) (test : σ → ℕ → Prop) (s : σ) (b : Bool) {xs : List ℕ}
    (h : first step test s b xs) : decide (xs.length%2=1)=b := by
  induction xs generalizing s b with
  | nil => exact False.elim h
  | cons p ps ih =>
    cases ps with
    | nil => simpa [first] using h.1.symm
    | cons q qs =>
      have hh := ih (step s p) (!b) (by exact h.2)
      simp only [List.length_cons] at hh ⊢
      cases b <;> simp_all <;> omega

/-- The exact finite expansion in the BJS first-failure layers, valid for
any descending prime list and either starting parity. -/
theorem expansion (D : ℝ) (ps : List ℕ) (ord : ps.Pairwise (· > ·)) (b : Bool) :
    total (· * ·) (fun (a p : ℕ) => (a:ℝ)*p^3<D) NestedDivisors.reciprocal 1 b ps =
      density NestedDivisors.reciprocal ps + (if b then 1 else -1)*
      ∑ k ∈ range (ps.length+1), if decide (k%2=1)=b then layer D ps k else 0 := by
  let check (a p : ℕ) := (a:ℝ)*p^3<D
  let t := NestedDivisors.reciprocal
  let V := fun p => density t (ps.filter (· < p))
  rw [total_failures (· * ·) check t V 1 b ps ord.nodup (consistent_filter t ps ord)]
  congr 2
  rw [failures,←List.sum_toFinset _ (List.nodup_sublists'.mpr ord.nodup)]
  change ∑ xs ∈ NestedDivisors.terms ps, _ = ∑ k ∈ range (ps.length+1), _
  have ins (P : Prop) [Decidable P] (f : List ℕ → ℝ) : (if P then ∑ x ∈ NestedDivisors.terms ps, f x else 0) =
      ∑ x ∈ NestedDivisors.terms ps, if P then f x else 0 := by by_cases h : P <;> simp [h]
  simp_rw [layer,ins]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro xs mem
  have sub := List.mem_sublists'.mp (List.mem_toFinset.mp mem)
  have cap := mem_range.mpr (Nat.lt_succ_of_le sub.length_le)
  rw [miss_eq,Finset.sum_eq_single xs.length]
  · by_cases hb : decide (xs.length%2=1)=b
    · simp only [hb,if_true,true_and,eq_self]
      rfl
    · have no : ¬ first (· * ·) check 1 b xs := fun h => hb (first_parity _ _ _ _ h)
      simp [hb,no]
  · intro k _ ne; simp [Ne.symm ne]
  · intro h; exact False.elim (h cap)

/-- Specialization to the modulus and the actual prime list used by the paper. -/
theorem ordinary_expansion (n mark : ℕ) (b : Bool) :
    bw n mark NestedDivisors.reciprocal b = Vb n + (if b then 1 else -1)*
      ∑ k ∈ range ((ordinary n).length+1), if decide (k%2=1)=b then layer (level n mark) (ordinary n) k else 0 := by
  have ord : (ordinary n).Pairwise (· > ·) := (Finset.sortedGT_sort _).pairwise
  have dens : density NestedDivisors.reciprocal (ordinary n)=Vb n := by
    rw [density,←List.prod_toFinset _ ord.nodup]; rfl
  rw [←dens]; exact expansion _ _ ord b

end
end LegendreP2.NestedFirstFailure
