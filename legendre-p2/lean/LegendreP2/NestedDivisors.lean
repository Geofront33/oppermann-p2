module

public import LegendreP2.NestedWeights
public import LegendreP2.Richert
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators

@[expose] public section

namespace LegendreP2.NestedDivisors
open Finset NestedWeights
open scoped Classical
noncomputable section

private theorem before (b d : ℕ) : (∑ m ∈ Ioc 0 b, divides m d) = (b/d:ℕ) := by
  rw [←Nat.Ioc_filter_dvd_card_eq_div]
  simp only [divides,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

/-- Count the actual multiples in the open square window, with the same
discontinuous remainder as the bilinear theorem. -/
theorem count (n d : ℕ) :
    (∑ m ∈ WindowMass.interval n, divides m d) =
    2*(n:ℝ)/d+Bilinear.remainder (n^2:ℕ) (n^2+2*n:ℕ) d := by
  have win : WindowMass.interval n = Ioc (n^2) (n^2+2*n) := by
    ext x; simp only [WindowMass.interval,mem_Ioo,mem_Ioc]; constructor <;> rintro ⟨a,b⟩ <;>
      exact ⟨a,by nlinarith⟩
  have union : Ioc 0 (n^2) ∪ Ioc (n^2) (n^2+2*n) = Ioc 0 (n^2+2*n) := by
    ext x; simp only [mem_union,mem_Ioc]; omega
  have dis : Disjoint (Ioc 0 (n^2)) (Ioc (n^2) (n^2+2*n)) := by
    apply disjoint_left.mpr; intro x l r; exact (not_lt.mpr (mem_Ioc.mp l).2) (mem_Ioc.mp r).1
  have h := Finset.sum_union (f:=fun m => divides m d) dis
  rw [union,before,before] at h
  have floor_eq (a : ℕ) : ⌊(a:ℝ)/d⌋ = (a/d:ℕ) := by
    rw [Int.floor_div_natCast,Int.floor_natCast,Int.natCast_ediv]
  have floor_real (a : ℕ) : (⌊(a:ℝ)/d⌋:ℤ) = ((a/d:ℕ):ℝ) := by rw [floor_eq]; norm_cast
  rw [win,Bilinear.remainder,floor_real,floor_real]
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  linear_combination -h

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

def terms (ps : List ℕ) := ps.sublists'.toFinset

theorem total_eq (next : σ → ℕ → σ) (test : σ → ℕ → Prop) (s : σ) (b : Bool)
    (ps : List ℕ) (hn : ps.Nodup) (t : ℕ → ℝ) :
    total next test t s b ps = ∑ xs ∈ terms ps, coefficient next test t s b xs := by
  rw [total,terms,List.sum_toFinset _ (List.nodup_sublists'.mpr hn)]

/-- Simultaneous selection from both sieves, optionally restricted to
multiples of a marked prime. The prime lists of the two sieves are disjoint.
No distribution assumption enters the identity. -/
theorem physical {σ τ : Type*} (stepS : σ → ℕ → σ) (testS : σ → ℕ → Prop) (s : σ) (sflag : Bool)
    (stepT : τ → ℕ → τ) (testT : τ → ℕ → Prop) (t : τ) (tflag : Bool)
    (S T : List ℕ) (nd : (S++T).Nodup) (pr : ∀ p∈S++T, p.Prime)
    (n mark : ℕ) (hm : mark=1 ∨ mark.Prime ∧ mark∉S++T) :
    let A := coefficient stepS testS (fun _ => 1) s sflag
    let B := coefficient stepT testT (fun _ => 1) t tflag
    let M := fun (xs ys : List ℕ) => xs.prod*ys.prod*mark
    (∑ m ∈ WindowMass.interval n,
      total stepS testS (divides m) s sflag S * total stepT testT (divides m) t tflag T * divides m mark) =
    ∑ xs ∈ terms S, ∑ ys ∈ terms T, A xs*B ys*
      (2*(n:ℝ)/(M xs ys)+Bilinear.remainder (n^2:ℕ) (n^2+2*n:ℕ) (M xs ys)) := by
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
  rw [←Finset.mul_sum,count]

def reciprocal (p : ℕ) : ℝ := (p:ℝ)⁻¹

private theorem reciprocal_prod (xs : List ℕ) : (xs.map reciprocal).prod = (xs.prod:ℝ)⁻¹ := by
  induction xs with
  | nil => simp
  | cons p ps ih => simp [reciprocal,Nat.cast_mul,ih,mul_comm]

/-- The double sieve's actual count splits exactly into the two independent
local means times H/mark, plus the signed sum of the physical floor errors. -/
theorem model_and_remainder {σ τ : Type*} (stepS : σ → ℕ → σ) (testS : σ → ℕ → Prop) (s : σ) (sflag : Bool)
    (stepT : τ → ℕ → τ) (testT : τ → ℕ → Prop) (t : τ) (tflag : Bool)
    (S T : List ℕ) (nd : (S++T).Nodup) (pr : ∀ p∈S++T, p.Prime)
    (n mark : ℕ) (hm : mark=1 ∨ mark.Prime ∧ mark∉S++T) :
    let A := coefficient stepS testS (fun _ => 1) s sflag
    let B := coefficient stepT testT (fun _ => 1) t tflag
    (∑ m ∈ WindowMass.interval n,
      total stepS testS (divides m) s sflag S * total stepT testT (divides m) t tflag T * divides m mark) =
    2*(n:ℝ)/mark * total stepS testS reciprocal s sflag S * total stepT testT reciprocal t tflag T +
      ∑ xs ∈ terms S, ∑ ys ∈ terms T, A xs*B ys*
        Bilinear.remainder (n^2:ℕ) (n^2+2*n:ℕ) (xs.prod*ys.prod*mark:ℕ) := by
  dsimp only
  rw [physical _ _ _ _ _ _ _ _ _ _ nd pr n mark hm]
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
end LegendreP2.NestedDivisors
