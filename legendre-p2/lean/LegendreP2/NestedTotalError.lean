module

public import LegendreP2.NestedListError

@[expose] public section

namespace LegendreP2.NestedAssembly

noncomputable section
open Finset NestedGeometry NestedWeights NestedConclusion
open scoped Classical BigOperators

def smallSupport (n : ℕ) (a : Bool) := (NestedDivisors.terms (small n)).filter (accepted smallNext smallTest 0 a)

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

private theorem error_small (n : ℕ) (a b upper : Bool) (p : ℕ) :
    error n a (b || upper) p = ∑ xs ∈ smallSupport n a,
      coefficient smallNext smallTest (fun _ => 1) 0 a xs * listError n b upper p xs.prod := by
  unfold error smallSupport listError
  rw [sum_filter]
  apply sum_congr rfl
  intro xs _
  by_cases acc : accepted smallNext smallTest 0 a xs
  · simp only [if_pos acc,Finset.mul_sum,mul_assoc]
  · simp [coefficient,acc]

private theorem n_geometry {n : ℕ} (hn : 2≤n) :
    1<X n ∧ (X n/2 ≤ (n^2:ℕ) ∧ ((n^2:ℕ):ℝ) ≤ 2*X n) ∧
      (X n/2 ≤ (n^2+2*n:ℕ) ∧ ((n^2+2*n:ℕ):ℝ) ≤ 2*X n) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold X; push_cast; constructor
  · nlinarith
  · constructor <;> constructor <;> nlinarith

/-- One complete term in the manuscript's actual `error`, with every
physical small and ordinary divisor included. -/
theorem weighted_error_bound {n : ℕ} (hn : 2≤n) (hl : 8900≤L n) (a b upper : Bool)
    (W : ℕ → ℝ) (hW : ∀ p, |W p|≤1) :
    |∑ p ∈ strictMarks n b, W p*error n a (b || upper) p| ≤
      ((smallSupport n a).card:ℝ)*oneWeightBudget (X n) := by
  obtain ⟨hx,hu,hv⟩ := n_geometry hn
  have sub (xs : List ℕ) (hs : xs∈smallSupport n a) :
      |∑ p ∈ strictMarks n b, W p*listError n b upper p xs.prod| ≤ oneWeightBudget (X n) := by
    obtain ⟨he,cap⟩ := nonzero_bounds hn hl hs
    have h := sourceError_bound hx hl b upper he cap hu hv (fun p => (W p:ℂ))
      (fun p => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hW p)
    rw [←listError_eq_source hx] at h
    simpa only [←Complex.ofReal_mul,←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] using h
  have eq : (∑ p ∈ strictMarks n b, W p*error n a (b || upper) p) =
      ∑ xs ∈ smallSupport n a, coefficient smallNext smallTest (fun _ => 1) 0 a xs*
        (∑ p ∈ strictMarks n b, W p*listError n b upper p xs.prod) := by
    simp only [error_small n a b upper,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro xs _
    apply sum_congr rfl
    intro p _
    ring
  rw [eq]
  calc
    _ ≤ ∑ xs ∈ smallSupport n a, |coefficient smallNext smallTest (fun _ => 1) 0 a xs*
        (∑ p ∈ strictMarks n b,W p*listError n b upper p xs.prod)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _xs ∈ smallSupport n a, oneWeightBudget (X n) := by
      apply sum_le_sum
      intro xs hs
      rw [abs_mul]
      have hh := mul_le_mul_of_nonneg_right (coeff_abs a xs) (abs_nonneg
        (∑ p ∈ strictMarks n b,W p*listError n b upper p xs.prod))
      exact hh.trans ((one_mul _).le.trans (sub xs hs))
    _ = _ := by simp

/-- The four signed summands in the joint base/marked expression fit within
three copies of the combined presieve support-count allowance. -/
theorem combined_error_bound {n : ℕ} (hn : 2≤n) (hl : 8900≤L n) :
    |combine n (error n)| ≤
      (((smallSupport n true).card:ℝ)+(smallSupport n false).card)*3*oneWeightBudget (X n) := by
  let B := oneWeightBudget (X n)
  have lp : 0≤L n := by linarith
  have hx := (n_geometry hn).1
  have hB : 0 ≤ B := by
    have ht : 0 ≤ Real.log (X n) := Real.log_nonneg hx.le
    have hp : 0 < X n := by linarith
    unfold B oneWeightBudget ceilingError; positivity
  have plain (a u : Bool) : |error n a u 1| ≤ ((smallSupport n a).card:ℝ)*B := by
    simpa only [strictMarks,Bool.false_eq_true,if_false,sum_singleton,one_mul,Bool.false_or]
      using weighted_error_bound hn hl a false u (fun _ => 1) (fun _ => by norm_num)
  have weight (p : ℕ) : |Richert.unitCharge (y n) p| ≤ 1 := by
    have ly : 0≤Real.log (y n) := by rw [y,Real.log_exp]; exact mul_nonneg (by norm_num [NestedModel.v,NestedModel.b]) lp
    rw [Richert.unitCharge,abs_of_nonneg (le_max_left ..),max_le_iff]
    exact ⟨zero_le_one,by linarith only [div_nonneg (Real.log_natCast_nonneg p) ly]⟩
  have marks := weighted_error_bound hn hl true true true (Richert.unitCharge (y n)) weight
  simp only [strictMarks,if_true,Bool.true_or] at marks
  let k : ℝ := 3-(NestedModel.b:ℝ)
  have hk : |k|≤1 := by norm_num [k,NestedModel.b]
  let T : ℝ := (smallSupport n true).card
  let F : ℝ := (smallSupport n false).card
  have base : |error n true false 1-(error n true true 1-error n false true 1)| ≤ T*B+(T*B+F*B) :=
    (abs_sub ..).trans (add_le_add (plain true false) ((abs_sub ..).trans (add_le_add (plain true true) (plain false true))))
  unfold combine
  apply (abs_sub ..).trans
  rw [abs_mul]
  change |k| * _ + _ ≤ (T+F)*3*B
  exact (add_le_add (mul_le_mul hk base (abs_nonneg _) zero_le_one) marks).trans
    (by dsimp [T,F,B]; nlinarith only [mul_nonneg (Nat.cast_nonneg (smallSupport n false).card) hB])

/-- Normalize the physical floor error with a support multiplicity k.
The same calculation serves the paper's raw bound and the sharper
bound using the exact number of accepted sublists. -/
theorem scaled_error_normalized {C : ℝ} (hd : Cutpoints.Dusart56 C)
    {n : ℕ} (hn : 2≤n) (hl : 8900≤L n) {k : ℝ} (hk : 0≤k)
    (budget : k*(((smallSupport n true).card:ℝ)+(smallSupport n false).card)*3*13*(0.19/0.27)^5
        ≤ Real.exp 65.2*72) :
    k*|combine n (error n)| < 0.00115*volume n := by
  have hX := (n_geometry hn).1
  have hx := zero_lt_one.trans hX
  have lp : 0<L n := by linarith
  let E := (0.38*L n)*(0.70*L n)*(0.27*L n)^5*(100*(1+L n))
  let B := X n^beta
  have ep : 0 ≤ E := by dsimp [E]; positivity
  have bp : 0 ≤ B := Real.rpow_nonneg hx.le _
  let ratio : ℝ := (0.19/0.27)^5
  have hratio : 0 ≤ ratio := by norm_num [ratio]
  have bval : oneWeightBudget (X n)=E*(13*B)*ratio := by
    unfold E B oneWeightBudget ceilingError; change _=(0.38*Real.log (X n))*(0.70*Real.log (X n))*
      (0.27*Real.log (X n))^5*(100*(1+Real.log (X n)))*(13*X n^beta)*ratio; unfold ratio; ring
  have bound : k*|combine n (error n)| ≤ Real.exp 65.2*B*(12+72*E) := by
    have raw := mul_le_mul_of_nonneg_left (combined_error_bound hn hl) hk
    rw [bval] at raw
    have cmp := mul_le_mul_of_nonneg_right budget (mul_nonneg bp ep)
    dsimp only [ratio] at raw
    apply raw.trans
    nlinarith only [cmp,mul_nonneg (Real.exp_pos 65.2).le bp]
  have density : 4/L n < BlockSieve.V (sieving n) := by
    apply FullScore.density hd ((by norm_num : (2500:ℝ)≤8900).trans hl)
    intro p hm
    obtain ⟨lo,pr⟩ := Nat.mem_primesBelow.mp hm
    have hp := Nat.lt_ceil.mp lo
    exact ⟨pr,hp.le.trans_eq (by unfold z; norm_num [NestedModel.u])⟩
  have root : Real.sqrt (X n) ≤ 2*n := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · unfold X; push_cast; have hp : (2:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
  let H := Real.sqrt (X n)*(4/L n)
  have hpos : 0<H := by dsimp [H]; positivity
  have hvol : H ≤ volume n := mul_le_mul root density.le (by positivity) (by positivity)
  have ident : B/Real.sqrt (X n) = Real.exp (-L n/58) := by
    dsimp only [B]
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx,Real.rpow_def_of_pos hx,←Real.exp_sub]
    congr 1
    change Real.log (X n)*beta-Real.log (X n)*(1/2)= -Real.log (X n)/58
    unfold beta; ring
  have scaled : k*|combine n (error n)|/H < 0.00115 := by
    apply lt_of_le_of_lt (div_le_div_of_nonneg_right bound hpos.le)
    calc
      _ = L n/4*(Real.exp 65.2*(B/Real.sqrt (X n)))*(12+72*E) := by
        dsimp only [H]; field_simp [lp.ne',(Real.sqrt_pos.mpr hx).ne']
      _ = L n/4*Real.exp (65.2-L n/58)*
          (12+72*100*(1+L n)*(0.38*L n)*(0.70*L n)*(0.27*L n)^5) := by
        rw [ident,←Real.exp_add]; dsimp [E]; ring_nf
      _ < _ := Tail.rectangle_error _ hl
  exact ((div_lt_iff₀ hpos).mp scaled).trans_le (mul_le_mul_of_nonneg_left hvol (by norm_num))

theorem combined_error_normalized {C : ℝ} (hd : Cutpoints.Dusart56 C)
    {n : ℕ} (hn : 2≤n) (hl : 8900≤L n)
    (count : ((smallSupport n true).card:ℝ)+(smallSupport n false).card ≤ Real.exp 66.43) :
    |combine n (error n)| < 0.00115*volume n := by
  have exp4 : Real.exp 66.43 ≤ 4*Real.exp 65.2 := by
    have a := Real.exp_le_exp.mpr (show (66.43:ℝ) ≤ 2*Real.log 2+65.2 by linarith only [Real.log_two_gt_d9])
    rw [Real.exp_add,show (2:ℝ)*Real.log 2 = (2:ℕ)*Real.log 2 by norm_num,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)] at a
    norm_num at a ⊢
    exact a
  have b := mul_le_mul_of_nonneg_right (count.trans exp4)
    (by norm_num : (0:ℝ)≤3*13*(0.19/0.27)^5)
  have res := scaled_error_normalized hd hn hl (k:=1) (by norm_num)
    (by nlinarith only [b,Real.exp_pos 65.2])
  simpa only [one_mul] using res

/-- Concrete assembly after eliminating an independent analytic remainder
hypothesis. The two inputs are the explicit linear-sieve model and the
finite presieve count. -/
theorem inSquare_of_main_and_count {C : ℝ} (hd : Cutpoints.Dusart56 C)
    {n : ℕ} (hn : 2≤n) (hl : 8900≤L n)
    (lower : model n*volume n ≤ combine n (main n))
    (count : ((smallSupport n true).card:ℝ)+(smallSupport n false).card ≤ Real.exp 66.43) :
    InSquare n := by
  apply inSquare_of_main_and_error hd hn hl lower
  exact (abs_lt.mp (combined_error_normalized hd hn hl count)).1.le

end
end LegendreP2.NestedAssembly
