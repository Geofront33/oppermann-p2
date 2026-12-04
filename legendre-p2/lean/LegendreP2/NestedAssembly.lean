module

public import LegendreP2.NestedConclusion
public import LegendreP2.NestedDivisors
public import LegendreP2.NestedSupport

@[expose] public section

namespace LegendreP2.NestedAssembly
open Finset NestedConclusion NestedWeights
open scoped Classical
noncomputable section

def X (n : ℕ) : ℝ := (n^2+2*n:ℕ)
def small (n : ℕ) := ((sieving n).filter (fun p : ℕ => (p:ℝ)<Real.exp 15)).sort (· ≥ ·)
def ordinary (n : ℕ) := ((sieving n).filter (fun p : ℕ => Real.exp 15 ≤ (p:ℝ))).sort (· ≥ ·)
def level (n p : ℕ) := if p=1 then X n^NestedGeometry.G else
  X n^(min NestedGeometry.G (2*NestedGeometry.beta-NestedGeometry.exponent (X n) p))/(p:ℝ)
def test (n mark : ℕ) : ℕ → ℕ → Prop := fun P q => (P:ℝ)*(q:ℝ)^3 < level n mark
def sw (n : ℕ) (t : ℕ → ℝ) (b : Bool) := total smallNext smallTest t 0 b (small n)
def bw (n p : ℕ) (t : ℕ → ℝ) (b : Bool) := total (· * ·) (test n p) t 1 b (ordinary n)

private theorem lists (n p : ℕ) : p∈small n++ordinary n ↔ p∈sieving n := by
  simp only [small,ordinary,List.mem_append,Finset.mem_sort,Finset.mem_filter]
  constructor
  · rintro (h|h) <;> exact h.1
  · intro h; by_cases w : (p:ℝ)<Real.exp 15
    · exact Or.inl ⟨h,w⟩
    · exact Or.inr ⟨h,le_of_not_gt w⟩

private theorem distinct (n : ℕ) : (small n++ordinary n).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨Finset.sort_nodup ..,Finset.sort_nodup ..,?_⟩
  intro p hp q hq eqn; subst q
  have a := (Finset.mem_filter.mp ((Finset.mem_sort ..).mp hp)).2
  have b := (Finset.mem_filter.mp ((Finset.mem_sort ..).mp hq)).2
  exact (not_lt_of_ge b) a

def clean (n m : ℕ) := ∀ p∈small n++ordinary n, ¬p ∣ m

private theorem rough_iff {n m : ℕ} (hm : m≠0) :
    clean n m ↔ ∀ p∈m.primeFactors, z n ≤ (p:ℝ) := by
  constructor
  · intro h p hp
    by_contra! lt
    exact h p ((lists n p).mpr (Nat.mem_primesBelow.mpr ⟨Nat.lt_ceil.mpr lt,Nat.prime_of_mem_primeFactors hp⟩))
      (Nat.dvd_of_mem_primeFactors hp)
  · intro h p hp dvd
    obtain ⟨lt,prime⟩ := Nat.mem_primesBelow.mp ((lists n p).mp hp)
    exact (Nat.lt_ceil.mp lt).not_ge (h p (prime.mem_primeFactors dvd hm))

private theorem charges {n m : ℕ} (hm : m≠0) (h : clean n m) (hy : 1<y n) :
    Richert.charges (y n) m = ∑ p ∈ marked n, Richert.unitCharge (y n) p * divides m p := by
  have eqn : (m.primeFactors.filter fun p : ℕ => (p:ℝ)<y n)=(marked n).filter (fun p => p∣m) := by
    ext p; simp only [marked,mem_filter,Nat.mem_primesBelow,Nat.lt_ceil]
    constructor
    · rintro ⟨hp,l⟩
      exact ⟨⟨⟨l,Nat.prime_of_mem_primeFactors hp⟩,(rough_iff hm).mp h p hp⟩,Nat.dvd_of_mem_primeFactors hp⟩
    · rintro ⟨⟨⟨lt,pr⟩,_⟩,dvd⟩; exact ⟨pr.mem_primeFactors dvd hm,lt⟩
  unfold Richert.charges
  calc
    _ = ∑ p ∈ m.primeFactors.filter (fun p : ℕ => (p:ℝ)<y n), Richert.unitCharge (y n) p := by
      rw [sum_filter]
      apply sum_congr rfl; intro p _
      split_ifs with lt
      · rfl
      · have log := Real.log_le_log (by linarith : 0<y n) (le_of_not_gt lt)
        exact max_eq_left (by linarith only [(one_le_div (Real.log_pos hy)).mpr log])
    _ = _ := by
      rw [eqn,sum_filter]
      apply sum_congr rfl; intro p _; by_cases dvd : p∣m <;> simp [dvd,divides]

/-- Apply the coefficients of the three signed sieve contributions. -/
def combine (n : ℕ) (f : Bool → Bool → ℕ → ℝ) :=
  (3-(NestedModel.b:ℝ))*(f true false 1-(f true true 1-f false true 1)) -
    ∑ p ∈ marked n,Richert.unitCharge (y n) p*f true true p

def raw (n : ℕ) (a b : Bool) (p : ℕ) :=
  ∑ m ∈ WindowMass.interval n, sw n (divides m) a * bw n p (divides m) b * divides m p

private theorem pointwise {n m : ℕ} (hm : m≠0) (hy : 1<y n) :
    combine n (fun a b p => sw n (divides m) a * bw n p (divides m) b * divides m p) ≤
      if clean n m then weight n m else 0 := by
  let ind : ℝ := if clean n m then 1 else 0
  have tests (p : ℕ) : (fun (P q : ℕ) => (P:ℝ)*q^3 < level n p) = test n p := by
    funext P q; simp [test]
  have joint (p : ℕ) := combined (small n) (ordinary n) m (level n p)
  have j (p : ℕ) := joint p
  simp only [tests] at j
  have lo : sw n (divides m) true * bw n 1 (divides m) false -
      (sw n (divides m) true - sw n (divides m) false)*bw n 1 (divides m) true ≤ ind := by simpa [sw,bw,clean,ind] using (j 1).1
  have hi (p : ℕ) : ind ≤ sw n (divides m) true * bw n p (divides m) true := by simpa [sw,bw,clean,ind] using (j p).2
  have lambdaPos : (0:ℝ) ≤ 3-(NestedModel.b:ℝ) := by norm_num [NestedModel.b]
  have divnn (p : ℕ) : 0 ≤ divides m p := by unfold divides; split <;> norm_num
  have chargeBound := sum_le_sum (s:=marked n) (fun p _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hi p) (divnn p))
      (le_max_left 0 (1-Real.log (p:ℝ)/Real.log (y n))))
  change (∑ p ∈ marked n,Richert.unitCharge (y n) p*(ind*divides m p)) ≤ _ at chargeBound
  unfold combine
  simp only [show divides m 1=1 by simp [divides],mul_one]
  rw [←sub_mul]
  apply (sub_le_sub (mul_le_mul_of_nonneg_left lo lambdaPos) chargeBound).trans
  by_cases cl : clean n m
  · simp only [ind,cl,if_true,mul_one,one_mul,weight,charges hm cl hy,le_refl]
  · simp [ind,cl]

theorem raw_lower {n : ℕ} (hl : 8900≤L n) :
    combine n (raw n) ≤ ∑ m ∈ Richert.rough n (z n), weight n m := by
  have hy : 1 < y n := Real.one_lt_exp_iff.mpr (mul_pos (by norm_num [NestedModel.v,NestedModel.b])
    (show 0<L n by linarith))
  have h := sum_le_sum (s:=WindowMass.interval n) (fun m hm =>
    pointwise (Nat.ne_zero_of_lt (mem_Ioo.mp hm).1) hy)
  have rhs : (∑ m ∈ WindowMass.interval n, if clean n m then weight n m else 0) =
      ∑ m ∈ Richert.rough n (z n),weight n m := by
    unfold Richert.rough
    rw [sum_filter]
    apply sum_congr rfl; intro m hm
    by_cases h : clean n m
    · simp only [if_pos h,if_pos ((rough_iff (Nat.ne_zero_of_lt (mem_Ioo.mp hm).1)).mp h)]
    · simp only [if_neg h,if_neg ((rough_iff (Nat.ne_zero_of_lt (mem_Ioo.mp hm).1)).not.mp h)]
  rw [←rhs]
  apply le_trans (le_of_eq ?_) h
  simp only [combine,raw,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [Finset.sum_comm (s:=WindowMass.interval n) (t:=marked n)]
  simp only [Finset.mul_sum]

def main (n : ℕ) (a b : Bool) (p : ℕ) :=
  2*(n:ℝ)/p * sw n NestedDivisors.reciprocal a * bw n p NestedDivisors.reciprocal b

def error (n : ℕ) (a b : Bool) (p : ℕ) :=
  ∑ xs ∈ NestedDivisors.terms (small n), ∑ ys ∈ NestedDivisors.terms (ordinary n),
    coefficient smallNext smallTest (fun _ => 1) 0 a xs *
    coefficient (· * ·) (test n p) (fun _ => 1) 1 b ys *
    Bilinear.remainder (n^2:ℕ) (n^2+2*n:ℕ) (xs.prod*ys.prod*p:ℕ)

def volume (n : ℕ) := 2*(n:ℝ)*BlockSieve.V (sieving n)

theorem pair_split (n : ℕ) (a b : Bool) (p : ℕ) (hp : p=1 ∨ p∈marked n) :
    raw n a b p = main n a b p + error n a b p := by
  have hpr (q : ℕ) (hq : q∈small n++ordinary n) := (Nat.mem_primesBelow.mp ((lists n q).mp hq)).2
  have hmark : p=1 ∨ p.Prime ∧ p∉small n++ordinary n := by
    rcases hp with h|h
    · exact Or.inl h
    · obtain ⟨pm,lo⟩ := mem_filter.mp h
      refine Or.inr ⟨(Nat.mem_primesBelow.mp pm).2,fun h' => ?_⟩
      exact (Nat.lt_ceil.mp (Nat.mem_primesBelow.mp ((lists n p).mp h')).1).not_ge lo
  exact NestedDivisors.model_and_remainder smallNext smallTest 0 a (· * ·) (test n p) 1 b
    (small n) (ordinary n) (distinct n) hpr n p hmark

theorem split (n : ℕ) : combine n (raw n) = combine n (main n) + combine n (error n) := by
  unfold combine
  simp only [pair_split _ _ _ _ (Or.inl rfl)]
  have eqn := sum_congr (s₁:=marked n) rfl (fun p hp =>
    congrArg (Richert.unitCharge (y n) p * ·) (pair_split n true true p (Or.inr hp)))
  rw [eqn]
  simp_rw [mul_add,Finset.sum_add_distrib]
  ring

/-- The normalized Richert sum retains the main-term lower bound minus the
one-sided floor error, both expressed per unit sieve volume. -/
theorem actual_ge_of_main_and_error {n : ℕ} (hn : 2≤n) (hl : 8900≤L n) {m e : ℝ}
    (lower : m * volume n ≤ combine n (main n))
    (rem : -(e * volume n) ≤ combine n (error n)) : m-e ≤ actual n := by
  have vol : 0 < volume n := by
    apply mul_pos (by positivity)
    exact BlockSieve.V_pos (fun p h => (Nat.mem_primesBelow.mp h).2)
  change m-e ≤ (∑ k ∈ Richert.rough n (z n), weight n k)/volume n
  apply (le_div_iff₀ vol).mpr
  apply le_trans _ (raw_lower hl)
  rw [split]
  linarith only [lower,rem]

theorem inSquare_of_main_and_error {C : ℝ} (hd : Cutpoints.Dusart56 C)
    {n : ℕ} (hn : 2≤n) (hl : 8900≤L n)
    (lower : model n * volume n ≤ combine n (main n))
    (rem : -(0.00115 * volume n) ≤ combine n (error n)) : InSquare n :=
  inSquare_of_model_comparison hd hn hl (actual_ge_of_main_and_error hn hl lower rem)

end
end LegendreP2.NestedAssembly
