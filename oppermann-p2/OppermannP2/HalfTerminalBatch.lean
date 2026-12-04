import OppermannP2.HalfTerminalQuadraticMass

/-! Pointwise and score bounds for the terminal batched marked-debit offer. -/

namespace OppermannP2.HalfTerminalBatch

open Finset
open HalfTerminalQuadratic (oldWeight)
open LegendreP2.Joint (hits)

def residual (a zeroBudget oneBudget u mark : ℕ) : ℕ :=
  min (a*oneBudget/zeroBudget) ((a-mark)*oneBudget/u)

theorem residual_bounds {a zeroBudget oneBudget u mark : ℕ}
    (positiveZero : 0 < zeroBudget) (positiveOne : 0 < oneBudget) :
    (residual a zeroBudget oneBudget u mark:ℝ) ≤ (a:ℝ)*oneBudget/zeroBudget ∧
      ((u:ℝ)/oneBudget)*residual a zeroBudget oneBudget u mark ≤ (a:ℝ)-(min a mark:ℕ) := by
  have first : residual a zeroBudget oneBudget u mark*zeroBudget ≤ a*oneBudget :=
    (Nat.mul_le_mul_right _ (min_le_left ..)).trans (Nat.div_mul_le_self ..)
  have second : residual a zeroBudget oneBudget u mark*u ≤ (a-mark)*oneBudget :=
    (Nat.mul_le_mul_right _ (min_le_right ..)).trans (Nat.div_mul_le_self ..)
  constructor
  · exact (le_div_iff₀ (Nat.cast_pos.mpr positiveZero)).mpr (by exact_mod_cast first)
  · have equate : ((residual a zeroBudget oneBudget u mark:ℝ)*u)/oneBudget =
        ((u:ℝ)/oneBudget)*residual a zeroBudget oneBudget u mark := by ring
    rw [←equate]
    apply (div_le_iff₀ (Nat.cast_pos.mpr positiveOne)).mpr
    rw [←Nat.cast_sub (min_le_left a mark),show a-min a mark=a-mark by omega]
    exact_mod_cast second

noncomputable def clippedWeight (H : Finset ℕ) (empty : Bool) (a c : ℝ) (mark : ℕ→ℝ) : ℝ :=
  if H.card=0 then oldWeight empty c a else
    if empty && decide (H.card=1) then ∑ p∈H, min a (mark p) else 0

/-- When the prefix is empty, all future primes share the entire score
budget. With one earlier hit, the remaining score budget is smaller. -/
theorem marked_upper (H : Finset ℕ) (empty : Bool) (score mark : ℕ→ℕ)
    {a zeroBudget oneBudget : ℕ} {single : ℝ}
    (positiveZero : 0 < zeroBudget) (positiveOne : 0 < oneBudget) (single_nonnegative : 0 ≤ single)
    (emptyBudget : empty=true → (∑ p∈H,score p) ≤ zeroBudget)
    (singleBudget : empty=false → (∑ p∈H,score p) ≤ oneBudget) :
    clippedWeight H empty a single (fun p => mark p) ≤ 
      oldWeight empty single a-∑ p∈H, ((score p:ℝ)/oneBudget)*
        oldWeight empty single (residual a zeroBudget oneBudget (score p) (mark p)) := by
  let C (p : ℕ) : ℝ := (score p:ℝ)/oneBudget
  have pos : (0:ℝ) < oneBudget := Nat.cast_pos.mpr positiveOne
  have zeroPos : (0:ℝ) < zeroBudget := Nat.cast_pos.mpr positiveZero
  have cnonneg (p : ℕ) : 0 ≤ C p := div_nonneg (Nat.cast_nonneg _) pos.le
  have coeffSum : ∑ p∈H,C p=(∑ p∈H,(score p:ℝ))/oneBudget := by
    simp [C,div_eq_mul_inv,sum_mul]
  by_cases none : H.card=0
  · have e := card_eq_zero.mp none
    simp [clippedWeight,e]
  cases empty
  · have scoreTotal : (∑ p∈H,(score p:ℝ)) ≤ oneBudget := by exact_mod_cast singleBudget rfl
    have capacity : ∑ p∈H,C p ≤ 1 := by
      rw [coeffSum,div_le_iff₀ pos,one_mul]
      exact scoreTotal
    simp only [clippedWeight,none,ite_false,Bool.false_and,oldWeight,Bool.false_eq_true]
    change 0 ≤ single-∑ p∈H,C p*single
    rw [←sum_mul]
    exact sub_nonneg.mpr (by simpa only [one_mul] using mul_le_mul_of_nonneg_right capacity single_nonnegative)
  · simp only [clippedWeight,none,ite_false,Bool.true_and,oldWeight,ite_true]
    change (if decide (H.card=1)=true then ∑ p∈H,min (a:ℝ) (mark p) else 0) ≤ 
      (a:ℝ)-∑ p∈H,C p*residual a zeroBudget oneBudget (score p) (mark p)
    by_cases unique : H.card=1
    · obtain ⟨p,hp⟩ := card_eq_one.mp unique
      have bound := (residual_bounds (a:=a) (u:=score p) (mark:=mark p) positiveZero positiveOne).2
      simp only [hp,card_singleton,decide_true,ite_true,sum_singleton]
      rw [Nat.cast_min] at bound
      dsimp [C]
      linarith only [bound]
    · simp only [unique,decide_false,Bool.false_eq_true,ite_false]
      have scoreTotal : (∑ p∈H,(score p:ℝ)) ≤ zeroBudget := by exact_mod_cast emptyBudget rfl
      have weightNonnegative : 0 ≤ (a:ℝ)*oneBudget/zeroBudget := by positivity
      apply sub_nonneg.mpr
      calc
        _ ≤ ∑ p∈H,C p*((a:ℝ)*oneBudget/zeroBudget) :=
          sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left
            (residual_bounds (a:=a) (mark:=mark p) positiveZero positiveOne).1 (cnonneg p))
        _ = ((∑ p∈H,(score p:ℝ))/oneBudget)*((a:ℝ)*oneBudget/zeroBudget) := by rw [←sum_mul,coeffSum]
        _ ≤ ((zeroBudget:ℝ)/oneBudget)*((a:ℝ)*oneBudget/zeroBudget) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right scoreTotal pos.le) weightNonnegative
        _ = a := by field_simp [pos.ne',zeroPos.ne']

/-- Sum one batched extension against any nonnegative measure. Each
future prime contributes one signed fee on its own divisibility filter. -/
theorem weighted_marked_upper (support future : Finset ℕ) (mass single : ℕ → ℝ)
    (empty : ℕ → Bool) (score mark : ℕ → ℕ) {a zeroBudget oneBudget : ℕ}
    (positiveZero : 0 < zeroBudget) (positiveOne : 0 < oneBudget)
    (nonnegative : ∀ m ∈ support, 0 ≤ mass m ∧ 0 ≤ single m)
    (emptyBudget : ∀ m ∈ support, empty m=true → (∑ p∈hits future m,score p) ≤ zeroBudget)
    (singleBudget : ∀ m ∈ support, empty m=false → (∑ p∈hits future m,score p) ≤ oneBudget) :
    (∑ m∈support,mass m*clippedWeight (hits future m) (empty m) a (single m) (fun p => mark p)) ≤
      (∑ m∈support,mass m*oldWeight (empty m) (single m) a) +
        ∑ p∈future,((score p:ℝ)/oneBudget)*
          ∑ m∈support.filter (fun m => p∣m),
            -(mass m*oldWeight (empty m) (single m) (residual a zeroBudget oneBudget (score p) (mark p))) := by
  let coeff (p : ℕ) : ℝ := (score p:ℝ)/oneBudget
  let old (m : ℕ) (x : ℝ) := oldWeight (empty m) (single m) x
  let next (p : ℕ) := residual a zeroBudget oneBudget (score p) (mark p)
  calc
    _ ≤ ∑ m∈support,mass m*(old m a-∑ p∈hits future m,coeff p*old m (next p)) :=
      sum_le_sum fun m member => mul_le_mul_of_nonneg_left
        (marked_upper (hits future m) (empty m) score mark positiveZero positiveOne
          (nonnegative m member).2 (emptyBudget m member) (singleBudget m member))
        (nonnegative m member).1
    _ = (∑ m∈support,mass m*old m a) -
          ∑ m∈support,mass m*(∑ p∈hits future m,coeff p*old m (next p)) := by
      simp only [mul_sub,sum_sub_distrib]
    _ = (∑ m∈support,mass m*old m a) +
          ∑ m∈support, ∑ p∈future, if p∣m then coeff p*(-(mass m*old m (next p))) else 0 := by
      rw [sub_eq_add_neg,←sum_neg_distrib]
      congr 1
      apply sum_congr rfl
      intro m inside
      simp only [hits,sum_filter,mul_sum,←sum_neg_distrib]
      apply sum_congr rfl
      intro p fresh
      split <;> ring
    _ = _ := by
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro p member
      rw [sum_filter,mul_sum]
      apply sum_congr rfl
      intro m inside
      by_cases divides : p∣m <;> simp [divides, coeff, old, next]

/-- The total cost of distinct new hits at a fixed actual divisor is
bounded by the physical score left over after that divisor. -/
theorem dividingScore_sum {P : Finset ℕ} {m d extent fixed : ℕ} (score : ℕ→ℕ)
    (mpos : 0 < m) (divides : d ∣ m) (size : m^128 ≤ 2^extent) (lower : 2^fixed ≤ d^128)
    (pr : ∀p∈P,p.Prime) (cop : ∀p∈P,d.Coprime p) (scores : ∀p∈P,2^(score p) ≤ p^128) :
    (∑ p∈hits P m,score p) ≤ extent-fixed := by
  let H := hits P m
  have hit (p : ℕ) (hp : p∈H) := mem_filter.mp hp
  have product : (∏ p∈H,p) ∣ m :=
    prod_primes_dvd m (fun p hp => (pr p (hit p hp).1).prime) (fun p hp => (hit p hp).2)
  have coprime : d.Coprime (∏ p∈H,p) :=
    Nat.coprime_prod_right_iff.mpr (fun p hp => cop p (hit p hp).1)
  have whole := Nat.le_of_dvd mpos (coprime.mul_dvd_of_dvd_of_dvd divides product)
  have powerSum (S : Finset ℕ) : (2:ℕ)^(∑ p∈S,score p) = ∏ p∈S,2^(score p) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert p S hp ih => rw [sum_insert hp,pow_add,ih,prod_insert hp]
  have scoresProduct : 2^(∑ p∈H,score p) ≤ (∏ p∈H,p)^128 := calc
    _ = ∏ p∈H,2^(score p) := powerSum H
    _ ≤ ∏ p∈H,p^128 := prod_le_prod' (fun p hp => scores p (hit p hp).1)
    _ = (∏ p∈H,p)^128 := prod_pow H 128 id
  have result : (2:ℕ)^(fixed+∑ p∈H,score p) ≤ 2^extent := calc
    _ = 2^fixed*2^(∑ p∈H,score p) := pow_add ..
    _ ≤ d^128*(∏ p∈H,p)^128 := Nat.mul_le_mul lower scoresProduct
    _ = (d*(∏ p∈H,p))^128 := (mul_pow ..).symm
    _ ≤ m^128 := Nat.pow_le_pow_left whole _
    _ ≤ _ := size
  have last := (Nat.pow_le_pow_iff_right (by decide : (1:ℕ) < 2)).mp result
  change (∑ p∈H,score p) ≤ extent-fixed
  omega

#print axioms marked_upper
#print axioms weighted_marked_upper
#print axioms dividingScore_sum

end OppermannP2.HalfTerminalBatch
