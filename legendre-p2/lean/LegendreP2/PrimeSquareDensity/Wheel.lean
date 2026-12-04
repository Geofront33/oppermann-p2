module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic

@[expose] public section
namespace LegendreP2.PrimeSquareDensity
open Finset
private def cell (k : ℕ) : ℕ :=
  if k%2≠0 ∧ k%3≠0 ∧ k%5≠0 ∧ k%7≠0 ∧ k%11≠0 ∧ k%13≠0 then 1 else 0

private def wheelPrefix : ℕ → ℕ
  | 0 => 0
  | n+1 => wheelPrefix n + cell n

private def Bound (n c : ℕ) : Prop := 1001*c ≤ 192*n+4000 ∧ 192*n ≤ 1001*c+4000
private instance (n c : ℕ) : Decidable (Bound n c) := by unfold Bound; infer_instance

private def scan (a c : ℕ) : ℕ → Bool
  | 0 => decide (Bound a c)
  | k+1 => decide (Bound a c) && scan (a+1) (c+cell a) k

private theorem scan_sound {a k : ℕ} (h : scan a (wheelPrefix a) k = true) :
    ∀ j ≤ k, Bound (a+j) (wheelPrefix (a+j)) := by
  induction k generalizing a with
  | zero => intro j hj; have := Nat.eq_zero_of_le_zero hj; subst j; exact of_decide_eq_true h
  | succ k ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp h
    intro j hj
    cases j with
    | zero => exact of_decide_eq_true first
    | succ j => simpa [Nat.add_assoc,Nat.add_comm 1] using ih (a:=a+1) rest j (by omega)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem period_bound : scan 0 0 30030 = true := by decide +kernel

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem period_total : wheelPrefix 30030 = 5760 := by decide +kernel

private theorem periodic (n : ℕ) : cell (30030+n) = cell n := by
  simp [cell,Nat.add_mod]

private theorem prefix_period (n : ℕ) : wheelPrefix (30030+n) = 5760 + wheelPrefix n := by
  induction n with
  | zero => exact period_total
  | succ n ih => change wheelPrefix (30030+n)+cell (30030+n) = 5760 + (wheelPrefix n+cell n)
                 rw [ih,periodic]; omega

private theorem bounded (n : ℕ) : Bound n (wheelPrefix n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n≤30030
    · simpa using scan_sound (a:=0) period_bound n h
    · have previous := ih (n-30030) (by omega)
      have eqn : n = 30030+(n-30030) := by omega
      rw [eqn,prefix_period]
      unfold Bound at previous ⊢
      omega

private theorem prefix_sum (n : ℕ) : ∑ k ∈ range n, cell k = wheelPrefix n := by
  induction n with
  | zero => simp [wheelPrefix]
  | succ n ih => rw [sum_range_succ,ih,wheelPrefix]

private theorem cell_prime {p : ℕ} (hp : p.Prime) (large : 13<p) : cell p=1 := by
  have aux {d : ℕ} (hd : 1<d) (hlt : d<p) : p%d≠0 := by
    intro eqn
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero eqn) with a|b <;> omega
  unfold cell
  apply if_pos
  exact ⟨aux (by decide) (by omega),aux (by decide) (by omega),aux (by decide) (by omega),
    aux (by decide) (by omega),aux (by decide) (by omega),aux (by decide) (by omega)⟩

/-- The six-prime wheel bounds the number of primes in a closed real interval,
including a prime at either endpoint. -/
theorem interval_count (S : Finset ℕ) {z t : ℝ} (hz : 8192 ≤ z) (ht : z ≤ t)
    (pr : ∀ p ∈ S, p.Prime) (bot : ∀ p ∈ S, z ≤ (p : ℝ)) :
    ((S.filter (fun p : ℕ => (p : ℝ)≤t)).card : ℝ) ≤ 192/1001*(t-z)+64 := by
  let a := ⌈z⌉₊
  let b := ⌊t⌋₊+1
  have za : z ≤ (a : ℝ) := Nat.le_ceil _
  have az := Nat.ceil_lt_add_one (by linarith : 0≤z)
  have tb : t < (b : ℝ) := by exact_mod_cast Nat.lt_floor_add_one t
  have bt : (b:ℝ) ≤ t+1 := by dsimp [b]; push_cast; linarith [Nat.floor_le (by linarith : 0≤t)]
  have ab : a ≤ b := Nat.ceil_le.mpr (ht.trans tb.le)
  let F := S.filter (fun p : ℕ => (p:ℝ)≤t)
  have sub : F ⊆ Ico a b := by
    intro p hp
    obtain ⟨mem,up⟩ := mem_filter.mp hp
    exact mem_Ico.mpr ⟨Nat.ceil_le.mpr (bot p mem), Nat.lt_succ_of_le (Nat.le_floor up)⟩
  have unit : ∀p∈F, cell p=1 := by
    intro p hp
    have mem := (mem_filter.mp hp).1
    exact cell_prime (pr _ mem) (by exact_mod_cast (show (13:ℝ)<p by linarith [bot p mem]))
  have atmost : F.card ≤ ∑ k∈Ico a b, cell k := by
    calc F.card = ∑ p∈F, cell p := by simp [sum_congr rfl unit]
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _
  have total := sum_range_add_sum_Ico cell ab
  rw [prefix_sum,prefix_sum] at total
  have low := (bounded a).2
  have high := (bounded b).1
  have arith : 1001*F.card+192*a ≤ 192*b+8000 := by omega
  have realArith : (1001:ℝ)*F.card+192*a ≤ 192*b+8000 := by exact_mod_cast arith
  change (F.card:ℝ) ≤ _
  linarith only [realArith,za,bt]

end LegendreP2.PrimeSquareDensity
