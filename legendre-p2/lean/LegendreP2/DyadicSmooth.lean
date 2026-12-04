module

public import LegendreP2.DyadicSquarefree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.PrimeFin

@[expose] public section

namespace LegendreP2.DyadicSmooth
open Finset Real
noncomputable section

/-- Squarefree integers in the actual half-open interval with all their
prime factors in the finite set P. The endpoints need not be integral. -/
def candidates (M : ℝ) (P : Finset ℕ) :=
  (Ico ⌈M⌉₊ ⌈2*M⌉₊).filter fun n => Squarefree n ∧ n.primeFactors⊆P

private theorem mem_candidates {M : ℝ} {P : Finset ℕ} {n : ℕ} :
    n∈candidates M P ↔ M≤n ∧ (n:ℝ)<2*M ∧ Squarefree n ∧ n.primeFactors⊆P := by
  simp only [candidates,mem_filter,mem_Ico,Nat.ceil_le,Nat.lt_ceil]
  tauto

theorem initial_density {M : ℝ} (pos : 0<M) (P : Finset ℕ) :
    ((candidates M P).card:ℝ)/M≤0.622+32/M := by
  have base := DyadicSquarefree.squarefree_interval pos.le (by linarith : M≤2*M)
  have sub : candidates M P ⊆ (Ico ⌈M⌉₊ ⌈2*M⌉₊).filter Squarefree := by
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1,(mem_filter.mp hn).2.1⟩
  have size : ((candidates M P).card:ℝ)≤((Ico ⌈M⌉₊ ⌈2*M⌉₊).filter Squarefree).card := by exact_mod_cast card_le_card sub
  apply (div_le_iff₀ pos).mpr
  rw [add_mul,div_mul_cancel₀ _ pos.ne']
  linarith

private theorem log_decomp {n : ℕ} (sq : Squarefree n) :
    log n = ∑ p∈n.primeFactors,log p := by
  have h : (∏ p∈n.primeFactors,(p:ℝ))=n := by
    rw [←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree sq]
  rw [←Real.log_prod (fun p hp => (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos).ne'),h]

private theorem smaller {M : ℝ} (pos : 0<M) {P : Finset ℕ} {p : ℕ} (hp : p.Prime) :
    (((candidates M P).filter (p∣·)).card) ≤ (candidates (M/p) P).card := by
  let S := (candidates M P).filter (p∣·)
  have f (n : ℕ) (hn : n∈S) : p*(n/p)=n :=
    Nat.mul_div_cancel' (mem_filter.mp hn).2
  apply card_le_card_of_injOn (fun n:ℕ => n/p)
  · intro n hn
    obtain ⟨lo,hi,sq,sub⟩ := mem_candidates.mp (mem_filter.mp hn).1
    have eqn : (p:ℝ)*(n/p:ℕ)=n := by exact_mod_cast f n hn
    have ppos : 0<(p:ℝ) := by exact_mod_cast hp.pos
    have nz : n≠0 := by intro eq; subst n; simp at lo; linarith
    have dvd : n/p∣n := ⟨p,by rw [mul_comm]; exact (f n hn).symm⟩
    apply mem_candidates.mpr
    refine ⟨(div_le_iff₀ ppos).mpr (by linarith),?_,sq.squarefree_of_dvd dvd,(Nat.primeFactors_mono dvd nz).trans sub⟩
    rw [←mul_div_assoc]
    apply (lt_div_iff₀ ppos).mpr
    linarith
  · intro n hn m hm eq
    exact (f n hn).symm.trans ((congrArg (p*·) eq).trans (f m hm))

/-- The exact logarithmic recursion beneath the six finite mesh iterations
in the second volume. A prime counts once since each modulus is squarefree. -/
theorem log_recursion {M : ℝ} (large : 1<M) (P : Finset ℕ) (prime : ∀p∈P,p.Prime) :
    ((candidates M P).card:ℝ)/M ≤ (1/log M) *
      ∑ p∈P,(log p/p)*(((candidates (M/p) P).card:ℝ)/(M/p)) := by
  let C := candidates M P
  have pos : 0<M := by linarith
  have lm := log_pos large
  have id (n : ℕ) (hn : n∈C) : log n=∑ p∈P,if p∣n then log p else 0 := by
    obtain ⟨lo,_,sq,sub⟩ := mem_candidates.mp hn
    have same : P.filter (·∣n)=n.primeFactors := by
      ext p
      rw [mem_filter,Nat.mem_primeFactors]
      constructor
      · rintro ⟨inP,dvd⟩
        exact ⟨prime p inP,dvd,sq.ne_zero⟩
      · intro hp
        exact ⟨sub (Nat.mem_primeFactors.mpr hp),hp.2.1⟩
    rw [←sum_filter,same,log_decomp sq]
  have raw : (C.card:ℝ)*log M≤∑ p∈P, log p*((candidates (M/p) P).card:ℝ) := calc
    _ ≤ ∑ n∈C,log n := by
      rw [←nsmul_eq_mul,←sum_const]
      exact sum_le_sum (fun n hn => log_le_log pos (mem_candidates.mp hn).1)
    _ = ∑ n∈C,∑ p∈P,if p∣n then log p else 0 := sum_congr rfl id
    _ = ∑ p∈P, log p*((C.filter (p∣·)).card:ℝ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      have pr := prime p hp
      apply mul_le_mul_of_nonneg_left _ (log_nonneg (by exact_mod_cast pr.one_le))
      exact_mod_cast smaller (P:=P) pos pr
  have normalize (p : ℕ) (hp : p∈P) : (log p/p)*(((candidates (M/p) P).card:ℝ)/(M/p)) =
      log p*((candidates (M/p) P).card:ℝ)/M := by
    have pp : (p:ℝ)≠0 := by exact_mod_cast (prime p hp).ne_zero
    field_simp
  rw [sum_congr rfl normalize,←sum_div]
  change (C.card:ℝ)/M ≤ _
  field_simp
  linarith only [raw]

end
end LegendreP2.DyadicSmooth
