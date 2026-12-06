import OppermannP2.Analytic.ScoreSieveOddTent

/-! Signed tent modes are grouped before applying each norm. Thus the
common endpoint or integral estimates can retain frequency cancellation. -/

namespace OppermannP2.ScoreSieveDyadicFrequencyExperiment

open Filter Finset
open scoped Topology

private theorem dyadic_partial {E : Type*} [AddCommMonoid E] (g : ℕ→E) (H : ℕ) (j : ℕ) :
    (∑ k ∈ range (H*2^j), g k) = (∑ k ∈ range H,g k) +
      ∑ i ∈ range j,∑ k ∈ Ico (H*2^i) (H*2^(i+1)),g k := by
  induction j with
  | zero => simp
  | succ j ih =>
    have le : H*2^j ≤ H*2^(j+1) := by rw [pow_succ]; exact Nat.mul_le_mul_left H (by omega)
    rw [←sum_range_add_sum_Ico g le,ih,sum_range_succ,add_assoc]

private theorem cutoff_tendsto {H : ℕ} (hp : 0 < H) :
    Tendsto (fun j : ℕ => H*2^j) atTop atTop := by
  refine tendsto_atTop_mono (f:=id) (fun j => ?_) tendsto_id
  refine (Nat.lt_pow_self (a:=2) (n:=j) (show 1 < (2:ℕ) by decide)).le.trans ?_
  exact Nat.le_mul_of_pos_left _ hp

/-- A signed series price where every dyadic band is paid as a whole.
The low band can be empty (`H=1`). The same budget can unify both signs. -/
theorem signed_blocks_le {f : ℤ→ℂ} {v : ℂ} (series : HasSum f v) (zero : f 0=0)
    {H : ℕ} (hp : 0 < H) {B cap : ℝ} (weight : ℕ→ℝ)
    (lo : ‖∑ k∈Ico 1 H,f k‖ + ‖∑ k∈Ico 1 H,f (-k:ℤ)‖ ≤ B)
    (band : ∀ i : ℕ,
      ‖∑ k∈Ico (H*2^i) (H*2^(i+1)),f k‖ +
        ‖∑ k∈Ico (H*2^i) (H*2^(i+1)),f (-k:ℤ)‖ ≤ weight i)
    (budget : ∀ j : ℕ,B + (∑ i∈range j,weight i) ≤ cap) : ‖v‖ ≤ cap := by
  let g (k : ℕ) := f k+f (-k:ℤ)
  have hs : HasSum g v := by simpa [g,zero] using series.nat_add_neg
  have g0 : g 0=0 := by simp [g,zero]
  have lo' : ‖∑ k∈range H,g k‖ ≤ B := by
    rw [←sum_range_add_sum_Ico g hp, sum_range_one,g0,zero_add]
    unfold g
    rw [sum_add_distrib]
    exact (norm_add_le _ _).trans lo
  have band' (i : ℕ) : ‖∑ k∈Ico (H*2^i) (H*2^(i+1)),g k‖ ≤ weight i := by
    unfold g
    rw [sum_add_distrib]
    exact (norm_add_le _ _).trans (band i)
  apply le_of_tendsto ((hs.tendsto_sum_nat.comp (cutoff_tendsto hp)).norm)
  apply Eventually.of_forall
  intro j
  change ‖∑ k∈range (H*2^j),g k‖ ≤ cap
  rw [dyadic_partial]
  calc
    _ ≤ ‖∑ k∈range H,g k‖+
          ∑ i∈range j,‖∑ k∈Ico (H*2^i) (H*2^(i+1)),g k‖ :=
            (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ ≤ B+∑ i∈range j,weight i := add_le_add lo' (sum_le_sum fun i _=>band' i)
    _ ≤ cap := budget j

/-- A finite geometric majorant can be priced by the same infinite
geometric sum at any cutoff. -/
theorem geometric_budget {q B : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (B0 : 0 ≤ B) (j : ℕ) :
    (∑ i∈range j,B*q^i) ≤ B/(1-q) := by
  rw [←mul_sum,div_eq_mul_inv,←tsum_geometric_of_lt_one q0 q1]
  exact mul_le_mul_of_nonneg_left
    ((summable_geometric_of_lt_one q0 q1).sum_le_tsum _ (fun i _ => pow_nonneg q0 i)) B0

#print axioms signed_blocks_le
#print axioms geometric_budget

end OppermannP2.ScoreSieveDyadicFrequencyExperiment
