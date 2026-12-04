module

public import LegendreP2.NestedResidual
public import LegendreP2.NestedAssembly

@[expose] public section

namespace LegendreP2.NestedAssembly

noncomputable section
open Finset NestedGeometry NestedWeights NestedConclusion
open scoped Classical BigOperators

private theorem sizes {n : ℕ} (hX : 1<X n) :
    z n=X n^NestedGeometry.u ∧ y n=X n^vmax := by
  have hx := zero_lt_one.trans hX
  change Real.exp ((NestedModel.u:ℝ)*Real.log (X n))=_ ∧ Real.exp ((NestedModel.v:ℝ)*Real.log (X n))=_
  rw [Real.rpow_def_of_pos hx,Real.rpow_def_of_pos hx]
  constructor <;> congr 1 <;> norm_num [NestedModel.u,NestedModel.v,NestedModel.b,NestedGeometry.u,vmax] <;> ring

private theorem ordinary_order (n : ℕ) : (ordinary n).Pairwise (· > ·) := by
  have le : (ordinary n).Pairwise (· ≥ ·) := Finset.pairwise_sort .. 
  have ne : (ordinary n).Pairwise (· ≠ ·) := Finset.sort_nodup ..
  exact (le.and ne).imp (fun ⟨a,b⟩ => lt_of_le_of_ne a b.symm)

private theorem ordinary_mem {n q : ℕ} (hX : 1<X n) (b upper : Bool) :
    q∈ordinary n ↔ q.Prime ∧ (paperAxes (X n) b upper).ordinary q := by
  simp only [ordinary,Finset.mem_sort,mem_filter,sieving,Nat.mem_primesBelow,Nat.lt_ceil,
    paperAxes,(sizes hX).1]
  tauto

def strictMarks (n : ℕ) (b : Bool) : Finset ℕ := if b then marked n else {1}

private theorem marks_mem {n p : ℕ} (hX : 1<X n) (b upper : Bool) :
    p∈strictMarks n b ↔ (b=true → p.Prime) ∧ (paperAxes (X n) b upper).mark p := by
  cases b with
  | false => simp [strictMarks,paperAxes]
  | true =>
    obtain ⟨hz,hy⟩ := sizes hX
    simp only [strictMarks,if_true,marked,mem_filter,Nat.mem_primesBelow,Nat.lt_ceil,paperAxes,hz,hy,true_implies]
    tauto

private theorem level_match {n p : ℕ} (hX : 1<X n) (b upper : Bool) (hp : p∈strictMarks n b) :
    level n p=(paperAxes (X n) b upper).level p := by
  have h := (marks_mem hX b upper).mp hp
  cases b with
  | false => have he : p=1 := h.2; simp [he,level,paperAxes]
  | true => simp [level,paperAxes,(h.1 rfl).ne_one]

private theorem term_iff (n : ℕ) (ps : List ℕ) :
    ps∈NestedDivisors.terms (ordinary n) ↔ ps.Pairwise (· > ·) ∧ ∀ q ∈ ps,q∈ordinary n := by
  simp only [NestedDivisors.terms,List.mem_toFinset,List.mem_sublists']
  refine ⟨fun h => ⟨(ordinary_order n).sublist h,fun _ hm => h.subset hm⟩,?_⟩
  rintro ⟨ord,mem⟩
  exact List.sublist_of_subperm_of_pairwise (ord.nodup.subperm (fun _ h => mem _ h)) ord (ordinary_order n)

private def selected (n : ℕ) (b upper : Bool) :=
  ((strictMarks n b) ×ˢ NestedDivisors.terms (ordinary n)).filter (fun i =>
    supported (level n i.1) 1 (b || upper) i.2)

private theorem selected_to_source {n : ℕ} (hX : 1<X n) (b upper : Bool) {p : ℕ} {ps : List ℕ}
    (h : (p,ps)∈selected n b upper) :
    Source (X n) b upper p ps.prod ∧ factors ps.prod=ps := by
  obtain ⟨hpq,supp⟩ := mem_filter.mp h
  obtain ⟨pm,sm⟩ := mem_product.mp hpq
  obtain ⟨ord,all⟩ := (term_iff ..).mp sm
  have mem q (hq : q∈ps) := (ordinary_mem hX b upper).mp (all q hq)
  have pr q (hq : q∈ps) := (mem q hq).1
  have ff := factors_prod ord pr
  obtain ⟨pprime,mark⟩ := (marks_mem hX b upper).mp pm
  rw [level_match hX b upper pm] at supp
  refine ⟨?_,ff⟩
  unfold Source
  rw [ff]
  exact ⟨prod_pos (fun q h => (pr q h).one_le),pprime,mark,fun q h => (mem q h).2,ord,supp⟩

private theorem source_to_selected {n : ℕ} (hX : 1<X n) (b upper : Bool) {p d : ℕ}
    (src : Source (X n) b upper p d) : (p,factors d)∈selected n b upper := by
  obtain ⟨hd,pr,mark,all,ord,supp⟩ := src
  have pm := (marks_mem hX b upper).mpr ⟨pr,mark⟩
  have st : factors d ∈ NestedDivisors.terms (ordinary n) := (term_iff ..).mpr
    ⟨ord,fun q h => (ordinary_mem hX b upper).mpr ⟨Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp h),all q h⟩⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨pm,st⟩,by rw [level_match hX b upper pm]; exact supp⟩

def listError (n : ℕ) (b upper : Bool) (p e : ℕ) : ℝ :=
  ∑ ys ∈ NestedDivisors.terms (ordinary n),
    coefficient (· * ·) (test n p) (fun _ => 1) 1 (b || upper) ys *
      Bilinear.remainder (n^2:ℕ) (n^2+2*n:ℕ) (e*ys.prod*p:ℕ)

private theorem coefficient_one (n p : ℕ) (flag : Bool) (ys : List ℕ) :
    (coefficient (· * ·) (test n p) (fun _ => 1) 1 flag ys:ℂ) =
      if supported (level n p) 1 flag ys then parity ys else 0 := by
  have h : accepted (· * ·) (test n p) 1 flag ys ↔ supported (level n p) 1 flag ys := large_support ..
  by_cases acc : supported (level n p) 1 flag ys
  · rw [coefficient,if_pos (h.mpr acc),if_pos acc]
    simp [List.map_const',List.prod_replicate,parity]
  · rw [coefficient,if_neg (fun k => acc (h.mp k)),if_neg acc]; simp

/-- Exact bridge to the list-of-subsets coefficients in the physical
multiple-count expansion, at fixed small divisor. -/
theorem listError_eq_source {n : ℕ} (hX : 1<X n) (b upper : Bool) (W : ℕ → ℂ) (e : ℕ) :
    (∑ p ∈ strictMarks n b, W p*(listError n b upper p e:ℂ)) =
      sourceError (X n) b upper W (n^2:ℕ) (n^2+2*n:ℕ) e := by
  let f (i : ℕ × List ℕ) := (i.1,i.2.prod)
  have img : (selected n b upper).image f=Sources (X n) b upper := by
    ext i
    rw [mem_sources hX,mem_image]
    constructor
    · rintro ⟨j,hj,rfl⟩; exact (selected_to_source hX b upper hj).1
    · intro hs
      exact ⟨(i.1,factors i.2), source_to_selected hX b upper hs,
        Prod.ext rfl ((List.prod_reverse ..).trans (Nat.prod_primeFactorsList hs.1.ne'))⟩
  have inj : Set.InjOn f (selected n b upper) := by
    intro i hi j hj eq
    have di : i.2.prod=j.2.prod := congrArg Prod.snd eq
    exact Prod.ext (congrArg (Prod.fst (β:=ℕ)) eq)
      ((selected_to_source hX b upper hi).2.symm.trans ((congrArg factors di).trans (selected_to_source hX b upper hj).2))
  unfold sourceError
  rw [← img,Finset.sum_image inj]
  calc
    _ = ∑ i ∈ strictMarks n b ×ˢ NestedDivisors.terms (ordinary n), W i.1*
          (coefficient (· * ·) (test n i.1) (fun _ => 1) 1 (b || upper) i.2:ℂ) *
          (Bilinear.remainder (n^2:ℕ) (n^2+2*n:ℕ) (e*i.2.prod*i.1:ℕ):ℂ) := by
      rw [Finset.sum_product]
      simp only [listError,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,mul_assoc]
    _ = _ := by
      rw [selected,sum_filter]
      apply sum_congr rfl
      intro i hi
      rw [coefficient_one]
      by_cases supp : supported (level n i.1) 1 (b || upper) i.2
      · have j := (selected_to_source hX b upper (p:=i.1) (ps:=i.2) (mem_filter.mpr ⟨hi,supp⟩)).2
        simp only [f,if_pos supp,j,Nat.cast_mul]
        rw [mul_right_comm (e:ℝ) (i.2.prod:ℝ) (i.1:ℝ)]
      · simp only [if_neg supp,mul_zero,zero_mul]

end
end LegendreP2.NestedAssembly
