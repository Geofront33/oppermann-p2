import OppermannP2.Analytic.TailNestedDivisors
import OppermannP2.Analytic.TailNestedError

/-! The actual hard-window coefficients with a common nested sieve reference.
The pointwise and divisor support arguments adapt LegendreP2.NestedAssembly (Apache-2.0). -/

namespace OppermannP2.TailNestedWindow

open Finset Real LegendreP2 NestedConclusion NestedAssembly NestedWeights TailNestedError
open scoped Classical

noncomputable section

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

def rawAt (n A B : ℕ) (a b : Bool) (p : ℕ) :=
  ∑ m ∈ Ioc A B, sw n (divides m) a * bw n p (divides m) b * divides m p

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

theorem raw_lower_at {n A B : ℕ} (hl : 8900≤L n) :
    combine n (rawAt n A B) ≤ ∑ m ∈ TailModel.hardSupport A B (z n), weight n m := by
  have hy : 1 < y n := Real.one_lt_exp_iff.mpr (mul_pos (by norm_num [NestedModel.v,NestedModel.b])
    (show 0<L n by linarith))
  have h := sum_le_sum (s:=Ioc A B) (fun m hm =>
    pointwise (Nat.ne_zero_of_lt (mem_Ioc.mp hm).1) hy)
  have rhs : (∑ m ∈ Ioc A B, if clean n m then weight n m else 0) =
      ∑ m ∈ TailModel.hardSupport A B (z n),weight n m := by
    unfold TailModel.hardSupport
    rw [sum_filter]
    apply sum_congr rfl; intro m hm
    by_cases h : clean n m
    · simp only [if_pos h,if_pos ((rough_iff (Nat.ne_zero_of_lt (mem_Ioc.mp hm).1)).mp h)]
    · simp only [if_neg h,if_neg ((rough_iff (Nat.ne_zero_of_lt (mem_Ioc.mp hm).1)).not.mp h)]
  rw [←rhs]
  apply le_trans (le_of_eq ?_) h
  simp only [combine,rawAt,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [Finset.sum_comm (s:=Ioc A B) (t:=marked n)]
  simp only [Finset.mul_sum]

/-- The nested reciprocal main sum with the true number of integers in `(A,B]`. -/
def mainAt (n A B : ℕ) (a b : Bool) (p : ℕ) :=
  ((B-A:ℕ):ℝ)/p * sw n NestedDivisors.reciprocal a * bw n p NestedDivisors.reciprocal b

def volumeAt (n A B : ℕ) := ((B-A:ℕ):ℝ)*BlockSieve.V (sieving n)

theorem pair_split_at (n : ℕ) {A B : ℕ} (hAB : A ≤ B) (a b : Bool) (p : ℕ) (hp : p=1 ∨ p∈marked n) :
    rawAt n A B a b p = mainAt n A B a b p + errorAt n A B a b p := by
  have hpr (q : ℕ) (hq : q∈small n++ordinary n) := (Nat.mem_primesBelow.mp ((lists n q).mp hq)).2
  have hmark : p=1 ∨ p.Prime ∧ p∉small n++ordinary n := by
    rcases hp with h|h
    · exact Or.inl h
    · obtain ⟨pm,lo⟩ := mem_filter.mp h
      refine Or.inr ⟨(Nat.mem_primesBelow.mp pm).2,fun h' => ?_⟩
      exact (Nat.lt_ceil.mp (Nat.mem_primesBelow.mp ((lists n p).mp h')).1).not_ge lo
  exact TailNestedDivisors.model_and_remainder_at smallNext smallTest 0 a (· * ·) (test n p) 1 b
    (small n) (ordinary n) (distinct n) hpr hAB p hmark

theorem split_at (n : ℕ) {A B : ℕ} (hAB : A ≤ B) :
    combine n (rawAt n A B) = combine n (mainAt n A B) + combine n (errorAt n A B) := by
  unfold combine
  simp only [pair_split_at _ hAB _ _ _ (Or.inl rfl)]
  have eqn := sum_congr (s₁:=marked n) rfl (fun p hp =>
    congrArg (Richert.unitCharge (y n) p * ·) (pair_split_at n hAB true true p (Or.inr hp)))
  rw [eqn]
  simp_rw [mul_add,Finset.sum_add_distrib]
  ring

/-- The main term and its volume scale by the actual window length. -/
theorem main_lower_at {n A B : ℕ} (hn : 2 ≤ n) {mu : ℝ}
    (lower : mu * volume n ≤ combine n (main n)) :
    mu * volumeAt n A B ≤ combine n (mainAt n A B) := by
  let k : ℝ := ((B-A:ℕ):ℝ)/(2*(n:ℝ))
  have np : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have kp : 0 ≤ k := by dsimp [k]; positivity
  have same (a b : Bool) (p : ℕ) : mainAt n A B a b p = k * main n a b p := by
    unfold mainAt main k
    field_simp [np.ne']
  have marked_eq : (∑ p ∈ marked n, Richert.unitCharge (y n) p * mainAt n A B true true p) =
      k * ∑ p ∈ marked n, Richert.unitCharge (y n) p * main n true true p := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    rw [same]
    ring
  have combine_eq : combine n (mainAt n A B) = k * combine n (main n) := by
    unfold combine
    rw [marked_eq]
    simp only [same]
    ring
  have vol_eq : volumeAt n A B = k * volume n := by
    unfold volumeAt volume k
    field_simp [np.ne']
  rw [vol_eq,combine_eq,mul_left_comm]
  exact mul_le_mul_of_nonneg_left lower kp

/-- The inherited linear-sieve layers and finite local means at the same reference. -/
theorem dusart_main_at {C : ℝ} (hd : Cutpoints.Dusart56 C) {n A B : ℕ}
    (hn : 2 ≤ n) (hl : 8900 ≤ L n) :
    0.002196 * volumeAt n A B ≤ combine n (mainAt n A B) :=
  main_lower_at hn (square_main_from_dusart hd hn hl)

/-- The reference weights are the Richert weights used by this project. -/
theorem weight_eq {n : ℕ} (hl : 8900 ≤ L n) (m : ℕ) :
    weight n m = TailModel.hardWeight (X n) m := by
  unfold weight TailModel.hardWeight Richert.charges
  norm_num only [NestedModel.b, Rat.cast_div, Rat.cast_ofNat]
  congr 1
  apply sum_congr rfl
  intro p _
  unfold Richert.unitCharge y
  rw [log_exp]
  congr 1
  have lp : L n ≠ 0 := by linarith only [hl]
  have ev : (NestedModel.v:ℝ) = 125/263 := by norm_num [NestedModel.v,NestedModel.b]
  rw [ev]
  change 1-log (p:ℝ)/((125/263)*L n) = 1-(263/125)*log (p:ℝ)/L n
  field_simp [lp]

end
end OppermannP2.TailNestedWindow
