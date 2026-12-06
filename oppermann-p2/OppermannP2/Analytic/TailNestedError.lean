import LegendreP2.NestedTailFromDusart

/-! Arbitrary actual interval endpoints for the nested sieve error.
Adapted from the Apache-2.0 Legendre proofs in NestedListError and NestedTotalError. -/

namespace OppermannP2.TailNestedError

open Finset LegendreP2 NestedGeometry NestedWeights NestedConclusion NestedAssembly
open scoped Classical BigOperators

noncomputable section

private theorem ref_one {n : ℕ} (hn : 2 ≤ n) : 1 < X n := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold X
  push_cast
  nlinarith only [h, sq_nonneg (n:ℝ)]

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

def listErrorAt (n A B : ℕ) (b upper : Bool) (p e : ℕ) : ℝ :=
  ∑ ys ∈ NestedDivisors.terms (ordinary n),
    coefficient (· * ·) (test n p) (fun _ => 1) 1 (b || upper) ys *
      Bilinear.remainder A B (e*ys.prod*p:ℕ)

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
theorem listError_eq_source_at {n : ℕ} (hX : 1<X n) (A B : ℕ) (b upper : Bool) (W : ℕ → ℂ) (e : ℕ) :
    (∑ p ∈ strictMarks n b, W p*(listErrorAt n A B b upper p e:ℂ)) =
      sourceError (X n) b upper W A B e := by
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
          (Bilinear.remainder A B (e*i.2.prod*i.1:ℕ):ℂ) := by
      rw [Finset.sum_product]
      simp only [listErrorAt,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,mul_assoc]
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
/-- The signed remainder computed using the true endpoints and the shared sieve. -/
def errorAt (n A B : ℕ) (a b : Bool) (p : ℕ) :=
  ∑ xs ∈ NestedDivisors.terms (small n), ∑ ys ∈ NestedDivisors.terms (ordinary n),
    coefficient smallNext smallTest (fun _ => 1) 0 a xs *
    coefficient (· * ·) (test n p) (fun _ => 1) 1 b ys *
    Bilinear.remainder A B (xs.prod*ys.prod*p:ℕ)

private theorem nonzero_bounds {n : ℕ} {xs : List ℕ} {a : Bool} (hn : 2≤n) (hl : 8900≤L n)
    (ok : xs∈smallSupport n a) : 1≤xs.prod ∧ (xs.prod:ℝ) ≤ (X n)^(0.009:ℝ) := by
  obtain ⟨hm,acc⟩ := mem_filter.mp ok
  have sub : xs.Sublist (small n) := List.mem_sublists'.mp (List.mem_toFinset.mp hm)
  have ord : (small n).Pairwise (· ≥ ·) := Finset.pairwise_sort ..
  have pr q (hq : q∈xs) : q.Prime ∧ (q:ℝ)<Real.exp 15 := by
    obtain ⟨h,lt⟩ := Finset.mem_filter.mp ((Finset.mem_sort ..).mp (sub.subset hq))
    exact ⟨(Nat.mem_primesBelow.mp h).2,lt⟩
  have hx : 0<X n := by unfold X; positivity
  exact ⟨List.prod_pos (fun q h => (pr q h).1.pos),modulus_bound hx hl (ord.sublist sub) pr a acc⟩

private theorem coeff_abs (a : Bool) (xs : List ℕ) :
    |coefficient smallNext smallTest (fun _ => 1) 0 a xs| ≤ 1 := by
  by_cases acc : accepted smallNext smallTest 0 a xs
  · simp [coefficient,acc,List.map_const',List.prod_replicate,abs_pow]
  · simp [coefficient,acc]

private theorem error_small (n A B : ℕ) (a b upper : Bool) (p : ℕ) :
    errorAt n A B a (b || upper) p = ∑ xs ∈ smallSupport n a,
      coefficient smallNext smallTest (fun _ => 1) 0 a xs * listErrorAt n A B b upper p xs.prod := by
  unfold errorAt smallSupport listErrorAt
  rw [sum_filter]
  apply sum_congr rfl
  intro xs _
  by_cases acc : accepted smallNext smallTest 0 a xs
  · simp only [if_pos acc,Finset.mul_sum,mul_assoc]
  · simp [coefficient,acc]

/-- One complete term in the manuscript's actual `error`, with every
physical small and ordinary divisor included. -/
theorem weighted_error_bound {n A B : ℕ} (hn : 2≤n) (hl : 8900≤L n)
    (hu : X n/2 ≤ (A:ℝ) ∧ (A:ℝ) ≤ 2*X n) (hv : X n/2 ≤ (B:ℝ) ∧ (B:ℝ) ≤ 2*X n) (a b upper : Bool)
    (W : ℕ → ℝ) (hW : ∀ p, |W p|≤1) :
    |∑ p ∈ strictMarks n b, W p*errorAt n A B a (b || upper) p| ≤
      ((smallSupport n a).card:ℝ)*oneWeightBudget (X n) := by
  have hx := ref_one hn
  have sub (xs : List ℕ) (hs : xs∈smallSupport n a) :
      |∑ p ∈ strictMarks n b, W p*listErrorAt n A B b upper p xs.prod| ≤ oneWeightBudget (X n) := by
    obtain ⟨he,cap⟩ := nonzero_bounds hn hl hs
    have h := sourceError_bound hx hl b upper he cap hu hv (fun p => (W p:ℂ))
      (fun p => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hW p)
    rw [←listError_eq_source_at hx A B] at h
    simpa only [←Complex.ofReal_mul,←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] using h
  have eq : (∑ p ∈ strictMarks n b, W p*errorAt n A B a (b || upper) p) =
      ∑ xs ∈ smallSupport n a, coefficient smallNext smallTest (fun _ => 1) 0 a xs*
        (∑ p ∈ strictMarks n b, W p*listErrorAt n A B b upper p xs.prod) := by
    simp only [error_small n A B a b upper,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro xs _
    apply sum_congr rfl
    intro p _
    ring
  rw [eq]
  calc
    _ ≤ ∑ xs ∈ smallSupport n a, |coefficient smallNext smallTest (fun _ => 1) 0 a xs*
        (∑ p ∈ strictMarks n b,W p*listErrorAt n A B b upper p xs.prod)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _xs ∈ smallSupport n a, oneWeightBudget (X n) := by
      apply sum_le_sum
      intro xs hs
      rw [abs_mul]
      have hh := mul_le_mul_of_nonneg_right (coeff_abs a xs) (abs_nonneg
        (∑ p ∈ strictMarks n b,W p*listErrorAt n A B b upper p xs.prod))
      exact hh.trans ((one_mul _).le.trans (sub xs hs))
    _ = _ := by simp

/-- The four signed summands in the joint base/marked expression fit within
three copies of the combined presieve support-count allowance. -/
theorem combined_error_bound {n A B : ℕ} (hn : 2≤n) (hl : 8900≤L n)
    (hu : X n/2 ≤ (A:ℝ) ∧ (A:ℝ) ≤ 2*X n) (hv : X n/2 ≤ (B:ℝ) ∧ (B:ℝ) ≤ 2*X n) :
    |combine n (errorAt n A B)| ≤
      (((smallSupport n true).card:ℝ)+(smallSupport n false).card)*3*oneWeightBudget (X n) := by
  let price := oneWeightBudget (X n)
  have lp : 0≤L n := by linarith
  have hx := ref_one hn
  have hB : 0 ≤ price := by
    have ht : 0 ≤ Real.log (X n) := Real.log_nonneg hx.le
    have hp : 0 < X n := by linarith
    unfold price oneWeightBudget ceilingError; positivity
  have plain (a u : Bool) : |errorAt n A B a u 1| ≤ ((smallSupport n a).card:ℝ)*price := by
    simpa only [strictMarks,Bool.false_eq_true,if_false,sum_singleton,one_mul,Bool.false_or]
      using weighted_error_bound hn hl hu hv a false u (fun _ => 1) (fun _ => by norm_num)
  have weight (p : ℕ) : |Richert.unitCharge (y n) p| ≤ 1 := by
    have ly : 0≤Real.log (y n) := by rw [y,Real.log_exp]; exact mul_nonneg (by norm_num [NestedModel.v,NestedModel.b]) lp
    rw [Richert.unitCharge,abs_of_nonneg (le_max_left ..),max_le_iff]
    exact ⟨zero_le_one,by linarith only [div_nonneg (Real.log_natCast_nonneg p) ly]⟩
  have marks := weighted_error_bound hn hl hu hv true true true (Richert.unitCharge (y n)) weight
  simp only [strictMarks,if_true,Bool.true_or] at marks
  let k : ℝ := 3-(NestedModel.b:ℝ)
  have hk : |k|≤1 := by norm_num [k,NestedModel.b]
  let T : ℝ := (smallSupport n true).card
  let F : ℝ := (smallSupport n false).card
  have base : |errorAt n A B true false 1-(errorAt n A B true true 1-errorAt n A B false true 1)| ≤ T*price+(T*price+F*price) :=
    (abs_sub ..).trans (add_le_add (plain true false) ((abs_sub ..).trans (add_le_add (plain true true) (plain false true))))
  unfold combine
  apply (abs_sub ..).trans
  rw [abs_mul]
  change |k| * _ + _ ≤ (T+F)*3*price
  exact (add_le_add (mul_le_mul hk base (abs_nonneg _) zero_le_one) marks).trans
    (by dsimp [T,F,price]; nlinarith only [mul_nonneg (Nat.cast_nonneg (smallSupport n false).card) hB])

def rectanglePenalty (L : ℝ) : ℝ :=
  (0.38*L)*(0.70*L)*(0.27*L)^5*(100*(1+L))

/-- The absolute floor discrepancy before normalization by window length. -/
theorem error_absolute {n A B : ℕ} (hn : 2≤n) (hl : 8900≤L n)
    (hu : X n/2 ≤ (A:ℝ) ∧ (A:ℝ) ≤ 2*X n)
    (hv : X n/2 ≤ (B:ℝ) ∧ (B:ℝ) ≤ 2*X n) :
    |combine n (errorAt n A B)| ≤
      Real.exp 65.2*X n^beta*(12+72*rectanglePenalty (L n))/10 := by
  have hX := ref_one hn
  have hx := zero_lt_one.trans hX
  have lp : 0<L n := by linarith
  let E := rectanglePenalty (L n)
  let R := X n^beta
  have ep : 0 ≤ E := by dsimp [E, rectanglePenalty]; positivity
  have bp : 0 ≤ R := Real.rpow_nonneg hx.le _
  let ratio : ℝ := (0.19/0.27)^5
  have hratio : 0 ≤ ratio := by norm_num [ratio]
  have bval : oneWeightBudget (X n)=E*(13*R)*ratio := by
    unfold E R rectanglePenalty oneWeightBudget ceilingError; change _=(0.38*Real.log (X n))*(0.70*Real.log (X n))*
      (0.27*Real.log (X n))^5*(100*(1+Real.log (X n)))*(13*X n^beta)*ratio; unfold ratio; ring
  have supportBudget : (10:ℝ)*(((smallSupport n true).card:ℝ)+(smallSupport n false).card)*3*13*ratio
      ≤ Real.exp 65.2*72 := by
    have b := mul_le_mul_of_nonneg_right (presieve_count n)
      (by norm_num [ratio] : 0 ≤ (10:ℝ)*3*13*ratio)
    dsimp [ratio] at b ⊢
    nlinarith only [b,Real.exp_pos 65.2]
  have bound : (10:ℝ)*|combine n (errorAt n A B)| ≤ Real.exp 65.2*R*(12+72*E) := by
    have raw := mul_le_mul_of_nonneg_left (combined_error_bound hn hl hu hv) (by norm_num : (0:ℝ)≤10)
    rw [bval] at raw
    have cmp := mul_le_mul_of_nonneg_right supportBudget (mul_nonneg bp ep)
    dsimp only [ratio] at raw
    apply raw.trans
    nlinarith only [cmp,mul_nonneg (Real.exp_pos 65.2).le bp]
  change |combine n (errorAt n A B)| ≤ Real.exp 65.2*R*(12+72*E)/10
  linarith only [bound]

private theorem rectangle_power_decay {height : ℝ} (hl : 8900 ≤ height) :
    (height/8900)^9 * Real.exp (65.2-height/58) ≤
      Real.exp (65.2-8900/58) * Real.exp (-(height-8900)/64) := by
  have hratio : 0 ≤ height/8900 := by linarith only [hl]
  have hrExp : height/8900 ≤ Real.exp ((height-8900)/8900) := by
    linarith only [Real.add_one_le_exp ((height-8900)/8900)]
  calc
    _ ≤ Real.exp ((height-8900)/8900)^9 * Real.exp (65.2-height/58) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hratio hrExp 9) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by norm_num; linarith only [hl])

private theorem rectangle_error_decay {height : ℝ} (hl : 8900 ≤ height) :
    height/4 * Real.exp (65.2-height/58) * (12+72*rectanglePenalty height) <
      0.00115 * Real.exp (-(height-8900)/64) := by
  let ratio := height / 8900
  let endpoint := 8900/4 * (12+72*rectanglePenalty 8900)
  have hp : 0 ≤ height := by linarith only [hl]
  have hr : 1 ≤ ratio := by dsimp [ratio]; linarith only [hl]
  have hlinear : 1 + height ≤ ratio * (1 + 8900) := by
    dsimp [ratio]
    linarith only [hl]
  have hpenalty : rectanglePenalty height ≤ ratio^8 * rectanglePenalty 8900 := calc
    _ = 0.03816809262 * height^7 * (1+height) := by unfold rectanglePenalty; ring
    _ ≤ 0.03816809262 * height^7 * (ratio*(1+8900)) :=
      mul_le_mul_of_nonneg_left hlinear (by positivity)
    _ = _ := by unfold rectanglePenalty; dsimp [ratio]; ring
  have hgross : 12 + 72*rectanglePenalty height ≤ ratio^8*(12 + 72*rectanglePenalty 8900) := by
    nlinarith only [hpenalty, (one_le_pow₀ hr : 1 ≤ ratio^8)]
  have hpoly : height/4 * (12 + 72*rectanglePenalty height) ≤ endpoint * ratio^9 := calc
    _ ≤ height/4 * (ratio^8*(12 + 72*rectanglePenalty 8900)) :=
      mul_le_mul_of_nonneg_left hgross (by positivity)
    _ = _ := by dsimp [endpoint,ratio]; ring
  have hExp : ratio^9 * Real.exp (65.2-height/58) ≤
      Real.exp (65.2-8900/58) * Real.exp (-(height-8900)/64) := rectangle_power_decay hl
  have hendpoint : endpoint * Real.exp (65.2-8900/58) < 0.00115 := by
    convert Tail.rectangle_error 8900 (by norm_num) using 1
    unfold endpoint rectanglePenalty
    ring
  calc
    _ = (height/4 * (12+72*rectanglePenalty height)) * Real.exp (65.2-height/58) := by ring
    _ ≤ endpoint * (ratio^9 * Real.exp (65.2-height/58)) := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ ≤ endpoint * (Real.exp (65.2-8900/58) * Real.exp (-(height-8900)/64)) :=
      mul_le_mul_of_nonneg_left hExp (by unfold endpoint rectanglePenalty; positivity)
    _ < _ := by
      rw [←mul_assoc]
      exact mul_lt_mul_of_pos_right hendpoint (Real.exp_pos _)

private theorem power_div_sqrt {n : ℕ} (hn : 2 ≤ n) :
    X n^beta / Real.sqrt (X n) = Real.exp (-L n/58) := by
  have hx := zero_lt_one.trans (ref_one hn)
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx,Real.rpow_def_of_pos hx,←Real.exp_sub]
  congr 1
  change Real.log (X n)*beta-Real.log (X n)*(1/2)= -Real.log (X n)/58
  unfold beta
  ring

/-- The normalized discrepancy decays exponentially beyond log height 8900. -/
theorem error_per_root_decay {n A B : ℕ} (hn : 2≤n) (hl : 8900≤L n)
    (hu : X n/2 ≤ (A:ℝ) ∧ (A:ℝ) ≤ 2*X n)
    (hv : X n/2 ≤ (B:ℝ) ∧ (B:ℝ) ≤ 2*X n) :
    |combine n (errorAt n A B)| <
      0.000115 * Real.exp (-(L n-8900)/64) * (Real.sqrt (X n)*(4/L n)) := by
  have hx := zero_lt_one.trans (ref_one hn)
  have lp : 0<L n := by linarith
  let E := rectanglePenalty (L n)
  let R := X n^beta
  have bound : (10:ℝ)*|combine n (errorAt n A B)| ≤ Real.exp 65.2*R*(12+72*E) := by
    linarith only [error_absolute hn hl hu hv]
  let H := Real.sqrt (X n)*(4/L n)
  have hpos : 0<H := by dsimp [H]; positivity
  have ident : R/Real.sqrt (X n) = Real.exp (-L n/58) := power_div_sqrt hn
  have scaled : (10:ℝ)*|combine n (errorAt n A B)|/H <
      0.00115 * Real.exp (-(L n-8900)/64) := by
    apply lt_of_le_of_lt (div_le_div_of_nonneg_right bound hpos.le)
    calc
      _ = L n/4*(Real.exp 65.2*(R/Real.sqrt (X n)))*(12+72*E) := by
        dsimp only [H]; field_simp [lp.ne',(Real.sqrt_pos.mpr hx).ne']
      _ = L n/4*Real.exp (65.2-L n/58)*(12+72*rectanglePenalty (L n)) := by
        rw [ident,←Real.exp_add]
        dsimp only [E]
        ring_nf
      _ < _ := rectangle_error_decay hl
  nlinarith only [(div_lt_iff₀ hpos).mp scaled]

/-- The rectangular A15 error in square-root length units. -/
theorem error_per_root {n A B : ℕ} (hn : 2≤n) (hl : 8900≤L n)
    (hu : X n/2 ≤ (A:ℝ) ∧ (A:ℝ) ≤ 2*X n)
    (hv : X n/2 ≤ (B:ℝ) ∧ (B:ℝ) ≤ 2*X n) :
    |combine n (errorAt n A B)| < 0.000115*(Real.sqrt (X n)*(4/L n)) := by
  have xp := zero_lt_one.trans (ref_one hn)
  have lp : 0 < L n := by linarith only [hl]
  have decay : Real.exp (-(L n-8900)/64) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [hl])
  refine (error_per_root_decay hn hl hu hv).trans_le ?_
  calc
    _ ≤ 0.000115*1*(Real.sqrt (X n)*(4/L n)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left decay (by norm_num)) (by positivity)
    _ = _ := by rw [mul_one]

/-- A simple window scale whose coefficient decreases from the initial log height. -/
theorem power_width_le_anchored_width {n : ℕ} (hn : 2 ≤ n) (hl : 8900 ≤ L n) :
    31.34 * Real.exp 65.2 * X n^beta * (L n)^9 ≤
      0.0524 * Real.sqrt (X n) * Real.exp (-(L n-8900)/64) := by
  have root := Real.sqrt_pos.mpr (zero_lt_one.trans (ref_one hn))
  have ident := (div_eq_iff root.ne').mp (power_div_sqrt hn)
  have anchor : (31.34:ℝ)*8900^9 * Real.exp (65.2-8900/58) ≤ 0.0524 := calc
    _ ≤ (31.34:ℝ)*8901^9 * Real.exp (65.2-8900/58) :=
      mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le
    _ = (31.34/0.688) * (0.688*(1+8900)^9 * Real.exp (65.2-8900/58)) := by ring
    _ ≤ (31.34/0.688) * 0.00115 :=
      mul_le_mul_of_nonneg_left (Tail.error_envelope 8900 le_rfl).le (by norm_num)
    _ ≤ _ := by norm_num
  calc
    _ = 31.34*(8900:ℝ)^9*Real.sqrt (X n) *
        ((L n/8900)^9 * (Real.exp 65.2 * Real.exp (-L n/58))) := by rw [ident]; ring
    _ = 31.34*(8900:ℝ)^9*Real.sqrt (X n) *
        ((L n/8900)^9 * Real.exp (65.2-L n/58)) := by rw [←Real.exp_add]; ring_nf
    _ ≤ 31.34*(8900:ℝ)^9*Real.sqrt (X n) *
        (Real.exp (65.2-8900/58) * Real.exp (-(L n-8900)/64)) :=
      mul_le_mul_of_nonneg_left (rectangle_power_decay hl) (by positivity)
    _ = (31.34*8900^9*Real.exp (65.2-8900/58)) *
        (Real.sqrt (X n) * Real.exp (-(L n-8900)/64)) := by ring
    _ ≤ 0.0524 * (Real.sqrt (X n) * Real.exp (-(L n-8900)/64)) :=
      mul_le_mul_of_nonneg_right anchor (by positivity)
    _ = _ := by ring

end
end OppermannP2.TailNestedError
