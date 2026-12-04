module

public import Mathlib.Data.List.Prime
public import LegendreP2.DyadicBlockMarks
public import LegendreP2.RosserAxisBound

@[expose] public section

namespace LegendreP2.DyadicBlockMachine
open Finset BlockSieve
open scoped Classical
noncomputable section

/-- The peak-one tent used by the second volume, on actual multiples. -/
def tentMass (n d : ℕ) : ℝ :=
  ∑m∈WindowMass.interval n, if d∣m then WindowMass.weight n m else 0

def discrepancy (n d : ℕ) : ℝ := tentMass n d - (n:ℝ)/d

theorem discrepancy_bound {n d : ℕ} (hn : 0<n) (hd : 0<d) :
    |discrepancy n d|≤min 1 ((d:ℝ)/(4*n)) := by
  unfold discrepancy tentMass
  rw [WindowMass.divisor_mass hd]
  exact latticeTent_discrepancy (by exact_mod_cast hn) (by exact_mod_cast hd) _

private theorem list_dvd {xs : List ℕ} (pr : ∀p∈xs,p.Prime) (distinct : xs.Nodup) (m : ℕ) :
    xs.prod∣m ↔ ∀p∈xs,p∣m := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    have pp := pr p List.mem_cons_self
    have tail (q : ℕ) (hq : q∈ps) := pr q (List.mem_cons_of_mem _ hq)
    have nodup := List.nodup_cons.mp distinct
    have cp : p.Coprime ps.prod := by
      rw [Nat.Prime.coprime_iff_not_dvd pp]
      intro dvd
      obtain ⟨q,hq,pq⟩ := pp.prime.dvd_prod_iff.mp dvd
      have e := (Nat.prime_dvd_prime_iff_eq pp (tail q hq)).mp pq
      exact nodup.1 (e.symm ▸ hq)
    simp only [List.prod_cons,List.forall_mem_cons]
    rw [←ih tail nodup.2]
    exact ⟨fun h=>⟨(dvd_mul_right p ps.prod).trans h,(dvd_mul_left ps.prod p).trans h⟩,
      fun h=>cp.mul_dvd_of_dvd_of_dvd h.1 h.2⟩

private theorem signed_indicator (xs : List ℕ) (m : ℕ) (pr : ∀p∈xs,p.Prime) (distinct : xs.Nodup) :
    (xs.map (fun p => -(if p∣m then 1 else 0 : ℝ))).prod =
      if xs.prod∣m then (-1:ℝ)^xs.length else 0 := by
  have e : (xs.map (fun p=> -(if p∣m then 1 else 0:ℝ))).prod =
      if ∀p∈xs,p∣m then (-1:ℝ)^xs.length else 0 := by
    induction xs with
    | nil => simp
    | cons p ps ih =>
      have sub q (h : q∈ps) := pr q (List.mem_cons_of_mem _ h)
      have e := ih sub (List.nodup_cons.mp distinct).2
      simp only [List.map_cons,List.prod_cons,e,List.forall_mem_cons,List.length_cons,pow_succ]
      by_cases a : p∣m <;> by_cases b : ∀q∈ps,q∣m <;> simp [a,b]
  by_cases dd : xs.prod∣m
  · simpa only [if_pos dd,if_pos ((list_dvd pr distinct m).mp dd)] using e
  · simpa only [if_neg dd,if_neg (mt (list_dvd pr distinct m).mpr dd)] using e

private theorem sum_monomials (n p : ℕ) (xs : List (List ℕ)) (hp : 0<p) :
    (∑m∈WindowMass.interval n, if p∣m then WindowMass.weight n m*
      (xs.map (fun q:List ℕ=>if q.prod∣m/p then (-1:ℝ)^q.length else 0)).sum else 0)=
      (xs.map (fun q=> (-1:ℝ)^q.length*tentMass n (p*q.prod))).sum := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons,List.sum_cons,←ih]
    unfold tentMass
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro m _
    by_cases h : p∣m
    · obtain ⟨k,rfl⟩ := h
      simp only [dvd_mul_right,if_true,Nat.mul_div_cancel_left _ hp,mul_dvd_mul_iff_left hp.ne']
      split_ifs <;> ring
    · have no : ¬p*q.prod∣m := fun hh=>h ((dvd_mul_right p _).trans hh)
      simp [h,no]

/-- The old sieve is evaluated on the cofactor of the mark. Each physical
term has modulus p*d even if the mark occurs again in the cofactor. -/
theorem upper_raw {n p j : ℕ} (hp : 0<p) (ss : List Rosser.SieveStep)
    (pr : ∀s∈ss,s.prime.Prime) (distinct : (ss.map Rosser.SieveStep.prime).Nodup) :
    raw n p (ss.map Rosser.SieveStep.prime).toFinset ≤
      ((Rosser.monomials ss true j).map (fun xs=>
        (-1:ℝ)^xs.length*((n:ℝ)/(p*xs.prod:ℕ)+discrepancy n (p*xs.prod)))).sum := by
  let terms := Rosser.monomials ss true j
  have co (m : ℕ) : (Rosser.evaluate (Rosser.dividesIndicator m) ss).upper j =
      (terms.map (fun xs=>if xs.prod∣m then (-1:ℝ)^xs.length else 0)).sum := by
    have eqn := Rosser.evaluate_monomials (fun q=>if q∣m then 1 else 0) ss true j
    change (Rosser.evaluate (Rosser.dividesIndicator m) ss).upper j =
      (terms.map (fun xs=>(xs.map (fun q=> -(if q∣m then 1 else 0:ℝ))).prod)).sum at eqn
    refine eqn.trans (congrArg List.sum ?_)
    apply List.map_congr_left
    intro xs hx
    have sub := Rosser.monomial_sublist hx
    exact signed_indicator xs m (by
      intro q hq;obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (sub.subset hq);exact pr s hs)
      (distinct.sublist sub)
  have masses : raw n p (ss.map Rosser.SieveStep.prime).toFinset ≤
      ∑m∈WindowMass.interval n, if p∣m then WindowMass.weight n m*
        (terms.map (fun xs=>if xs.prod∣m/p then (-1:ℝ)^xs.length else 0)).sum else 0 := by
    unfold raw
    apply sum_le_sum
    intro m _
    by_cases div : p∣m
    · have rough : Rough (ss.map Rosser.SieveStep.prime).toFinset (m/p) ↔
          ∀s∈ss,¬s.prime∣m/p := by simp [Rough]
      have bracket := (Rosser.pointwise_brackets ss (m/p) j).2
      have z := mul_le_mul_of_nonneg_left bracket (show 0≤WindowMass.weight n m from
        div_nonneg (le_max_left ..) (Nat.cast_nonneg _))
      rw [co] at z
      by_cases ok : Rough (ss.map Rosser.SieveStep.prime).toFinset (m/p)
      · simp only [Survives,div,ok,true_and,if_true]
        simpa only [if_pos (rough.mp ok),mul_one] using z
      · simp only [Survives,div,ok,true_and,if_true,if_false]
        simpa only [if_neg (mt rough.mpr ok),mul_zero] using z
    · simp [Survives,div]
  rw [sum_monomials n p terms hp] at masses
  simpa only [terms,discrepancy,add_sub_cancel] using masses

/-- Remainder of the upper-sieve expansion over one rectangle of actual
prime and modulus values. -/
def rectangle (n : ℕ) (P D : Finset ℕ) (w c : ℕ→ℝ) : ℝ :=
  ∑p∈P,∑d∈D,w p*c d*discrepancy n (p*d)

theorem rectangle_direct {n u v : ℕ} (hn : 0<n) (P D : Finset ℕ) (w c : ℕ→ℝ)
    (primeAxis : ∀p∈P, 0<p ∧ p≤2*u) (modAxis : ∀d∈D,0<d ∧ d≤2*v) :
    |rectangle n P D w c| ≤ ((∑p∈P,|w p|)*(∑d∈D,|c d|))*min 1 ((u:ℝ)*v/n) := by
  unfold rectangle
  calc
    _ ≤ ∑p∈P,|∑d∈D,w p*c d*discrepancy n (p*d)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑p∈P,∑d∈D,|w p*c d*discrepancy n (p*d)| :=
      sum_le_sum (fun p _=>abs_sum_le_sum_abs _ _)
    _ ≤ ∑p∈P,∑d∈D,(|w p|) * (|c d|) * min 1 ((u:ℝ)*v/n) := by
      apply sum_le_sum;intro p hp
      apply sum_le_sum;intro d hd
      rw [abs_mul,abs_mul]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      apply (discrepancy_bound hn (Nat.mul_pos (primeAxis p hp).1 (modAxis d hd).1)).trans
      apply min_le_min_left
      rw [Nat.cast_mul]
      have pp : (p:ℝ)≤2*u := by exact_mod_cast (primeAxis p hp).2
      have dd : (d:ℝ)≤2*v := by exact_mod_cast (modAxis d hd).2
      have le:=mul_le_mul pp dd (Nat.cast_nonneg _) (by positivity)
      apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast hn : (0:ℝ)<n)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α:=ℝ) n)]
    _ = _ := by simp only [←sum_mul,←mul_sum]

end
end LegendreP2.DyadicBlockMachine
