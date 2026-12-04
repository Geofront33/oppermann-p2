import OppermannP2.Analytic.TailEarlyActual
import LegendreP2.NestedDivisors

/-! Endpoint version of the divisor expansion in LegendreP2.NestedDivisors
(Apache-2.0), for the actual half-open window `(A,B]`. -/

namespace OppermannP2.TailNestedDivisors

open Finset LegendreP2 NestedWeights NestedDivisors
open scoped Classical

noncomputable section

private theorem count_at {A B : ℕ} (hAB : A ≤ B) (d : ℕ) :
    (∑ m ∈ Ioc A B, divides m d) =
      ((B-A:ℕ):ℝ)/d + Bilinear.remainder A B d :=
  TailEarlyActual.multipleMass_eq hAB d

private theorem factor (next : σ → ℕ → σ) (test : σ → ℕ → Prop) (s : σ) (b : Bool)
    (t : ℕ → ℝ) (xs : List ℕ) : coefficient next test t s b xs =
      coefficient next test (fun _ => 1) s b xs * (xs.map t).prod := by
  by_cases h : accepted next test s b xs
  · simp only [coefficient,if_pos h]
    clear h
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons,List.prod_cons]; rw [ih]; ring
  · simp only [coefficient,if_neg h,zero_mul]

private theorem prod_divides (ps : List ℕ) (hn : ps.Nodup) (hp : ∀ p∈ps, p.Prime) (m : ℕ) :
    (ps.map (divides m)).prod = divides m ps.prod := by
  induction ps with
  | nil => simp [divides]
  | cons p ps ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp hn
    have pri := hp p List.mem_cons_self
    have pr (q) (h : q∈ps) := hp q (List.mem_cons_of_mem _ h)
    have cp := (Nat.coprime_list_prod_right_iff (k:=p) (l:=ps)).mpr (fun q h =>
      (Nat.coprime_primes pri (pr q h)).mpr (fun e => notin (e ▸ h)))
    simp only [List.map_cons,List.prod_cons,ih nd pr,divides]
    by_cases a : p∣m <;> by_cases b : ps.prod∣m
    · simp [a,b,cp.mul_dvd_of_dvd_of_dvd a b]
    · have no : ¬p*ps.prod ∣ m := fun h => b ((dvd_mul_left ..).trans h)
      simp [a,b]
      exact (if_neg no).symm
    · have no : ¬p*ps.prod ∣ m := fun h => a ((dvd_mul_right ..).trans h)
      simp [a,b]
      exact (if_neg no).symm
    · have no : ¬p*ps.prod ∣ m := fun h => a ((dvd_mul_right ..).trans h)
      simp [a,b]
      exact (if_neg no).symm

/-- Simultaneous selection from both sieves, optionally restricted to
multiples of a marked prime. The prime lists of the two sieves are disjoint.
No distribution assumption enters the identity. -/
theorem physical_at {σ τ : Type*} (stepS : σ → ℕ → σ) (testS : σ → ℕ → Prop) (s : σ) (sflag : Bool)
    (stepT : τ → ℕ → τ) (testT : τ → ℕ → Prop) (t : τ) (tflag : Bool)
    (S T : List ℕ) (nd : (S++T).Nodup) (pr : ∀ p∈S++T, p.Prime)
    {A B : ℕ} (hAB : A ≤ B) (mark : ℕ) (hm : mark=1 ∨ mark.Prime ∧ mark∉S++T) :
    let cS := coefficient stepS testS (fun _ => 1) s sflag
    let cT := coefficient stepT testT (fun _ => 1) t tflag
    let M := fun (xs ys : List ℕ) => xs.prod*ys.prod*mark
    (∑ m ∈ Ioc A B,
      total stepS testS (divides m) s sflag S * total stepT testT (divides m) t tflag T * divides m mark) =
    ∑ xs ∈ terms S, ∑ ys ∈ terms T, cS xs*cT ys*
      (((B-A:ℕ):ℝ)/(M xs ys)+Bilinear.remainder A B (M xs ys)) := by
  dsimp only
  have nds := (List.nodup_append.mp nd).1
  have ndt := (List.nodup_append.mp nd).2.1
  have expn (m : ℕ) : total stepS testS (divides m) s sflag S *
      total stepT testT (divides m) t tflag T * divides m mark =
      ∑ xs ∈ terms S, ∑ ys ∈ terms T, coefficient stepS testS (fun _ => 1) s sflag xs *
        coefficient stepT testT (fun _ => 1) t tflag ys * divides m (xs.prod*ys.prod*mark) := by
    rw [total_eq _ _ _ _ _ nds,total_eq _ _ _ _ _ ndt,Finset.sum_mul,Finset.sum_mul]
    apply sum_congr rfl; intro xs hs
    rw [Finset.mul_sum,Finset.sum_mul]
    apply sum_congr rfl; intro ys ht
    rw [factor stepS testS s sflag,factor stepT testT t tflag]
    have sub : List.Sublist (xs++ys) (S++T) := (List.mem_sublists'.mp (List.mem_toFinset.mp hs)).append
      (List.mem_sublists'.mp (List.mem_toFinset.mp ht))
    have nxy := nd.sublist sub
    have px (p : ℕ) (hp : p∈xs++ys) := pr p (sub.subset hp)
    have eqn := prod_divides (xs++ys) nxy px m
    simp only [List.map_append,List.prod_append] at eqn
    have full : (xs.map (divides m)).prod * (ys.map (divides m)).prod * divides m mark =
        divides m (xs.prod*ys.prod*mark) := by
      rcases hm with rfl | ⟨prime,nmem⟩
      · simpa [divides] using eqn
      · have mem : mark ∉ xs++ys := fun h => nmem (sub.subset h)
        have e := prod_divides (mark::(xs++ys)) (List.nodup_cons.mpr ⟨mem,nxy⟩)
          (fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ prime) (px p)) m
        simpa only [List.map_cons,List.prod_cons,List.map_append,List.prod_append,mul_comm (divides m mark),
          mul_comm mark] using e
    linear_combination coefficient stepS testS (fun _ => 1) s sflag xs *
      coefficient stepT testT (fun _ => 1) t tflag ys * full
  simp_rw [expn]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro xs _
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro ys _
  rw [←Finset.mul_sum,count_at hAB]

private theorem reciprocal_prod (xs : List ℕ) : (xs.map reciprocal).prod = (xs.prod:ℝ)⁻¹ := by
  induction xs with
  | nil => simp
  | cons p ps ih => simp [reciprocal,Nat.cast_mul,ih,mul_comm]

/-- The double sieve's actual count splits exactly into the two independent
local means times H/mark, plus the signed sum of the physical floor errors. -/
theorem model_and_remainder_at {σ τ : Type*} (stepS : σ → ℕ → σ) (testS : σ → ℕ → Prop) (s : σ) (sflag : Bool)
    (stepT : τ → ℕ → τ) (testT : τ → ℕ → Prop) (t : τ) (tflag : Bool)
    (S T : List ℕ) (nd : (S++T).Nodup) (pr : ∀ p∈S++T, p.Prime)
    {A B : ℕ} (hAB : A ≤ B) (mark : ℕ) (hm : mark=1 ∨ mark.Prime ∧ mark∉S++T) :
    let cS := coefficient stepS testS (fun _ => 1) s sflag
    let cT := coefficient stepT testT (fun _ => 1) t tflag
    (∑ m ∈ Ioc A B,
      total stepS testS (divides m) s sflag S * total stepT testT (divides m) t tflag T * divides m mark) =
    ((B-A:ℕ):ℝ)/mark * total stepS testS reciprocal s sflag S * total stepT testT reciprocal t tflag T +
      ∑ xs ∈ terms S, ∑ ys ∈ terms T, cS xs*cT ys*
        Bilinear.remainder A B (xs.prod*ys.prod*mark:ℕ) := by
  dsimp only
  rw [physical_at _ _ _ _ _ _ _ _ _ _ nd pr hAB mark hm]
  simp_rw [mul_add,Finset.sum_add_distrib]
  congr 1
  rw [total_eq _ _ _ _ S (List.nodup_append.mp nd).1,total_eq _ _ _ _ T (List.nodup_append.mp nd).2.1,
    Finset.mul_sum (s:=terms S), Finset.sum_mul]
  apply sum_congr rfl; intro xs _
  rw [Finset.mul_sum]
  apply sum_congr rfl; intro ys _
  rw [factor stepS testS s sflag reciprocal,factor stepT testT t tflag reciprocal,reciprocal_prod,reciprocal_prod]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring


end
end OppermannP2.TailNestedDivisors
