module

public import LegendreP2.DyadicSmooth

@[expose] public section

namespace LegendreP2.DyadicSmooth.Mesh
open Finset Real

/-- Sum the increments of an increasing envelope, charging each increment only
on the open tail following its own mesh point. -/
theorem tail_envelope {P : Finset ℕ} {weight value : ℕ → ℝ} {c t U : ℕ → ℝ}
    {full : ℝ} (n : ℕ) (hw : ∀ p∈P, 0 ≤ weight p) (hc : 0 ≤ c 0)
    (mono : ∀ i<n, c i ≤ c (i+1)) (hfull : ∑ p∈P, weight p ≤ full)
    (tail : ∀ i<n, ∑ p∈P.filter (fun (p : ℕ) => t i < log p), weight p ≤ U i)
    (pointwise : ∀ i≤n, ∀ p∈P, log p ≤ t i → value p ≤ c i)
    (covers : ∀ p∈P, log p ≤ t n) :
    ∑ p∈P, weight p * value p ≤ c 0 * full + ∑ i∈range n, (c (i+1)-c i)*U i := by
  classical
  have partialSum (j : ℕ) (hj : j≤n) :
      ∑ p∈P, weight p * min (value p) (c j) ≤ c 0 * full + ∑ i∈range j, (c (i+1)-c i)*U i := by
    induction j with
    | zero =>
      simp only [range_zero,sum_empty,add_zero]
      calc
        _ ≤ ∑ p∈P, weight p * c 0 := sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (min_le_right ..) (hw p hp)
        _ = c 0 * ∑ p∈P, weight p := by rw [← sum_mul,mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left hfull hc
    | succ j ih =>
      have hlt : j<n := by omega
      have cm := mono j hlt
      let d := c (j+1)-c j
      have cross (p : ℕ) (hp : p∈P) : weight p * min (value p) (c (j+1)) ≤
          weight p * min (value p) (c j) + (if t j < log p then weight p * d else 0) := by
        by_cases h : t j < log p
        · rw [if_pos h, ←mul_add]
          apply mul_le_mul_of_nonneg_left _ (hw p hp)
          dsimp [d]
          rcases le_total (value p) (c j) with small|big
          · rw [min_eq_left small,min_eq_left (small.trans cm)]; linarith
          · rw [min_eq_right big]; linarith [min_le_right (value p) (c (j+1))]
        · have sm := pointwise j (by omega) p hp (le_of_not_gt h)
          simp [h,min_eq_left sm,min_eq_left (sm.trans cm)]
      rw [sum_range_succ,←add_assoc]
      calc
        _ ≤ ∑ p∈P, (weight p * min (value p) (c j) + (if t j < log p then weight p*d else 0)) := sum_le_sum cross
        _ = (∑ p∈P, weight p * min (value p) (c j)) + (∑ p∈P.filter (fun (p : ℕ) => t j < log p), weight p)*d := by
          rw [sum_add_distrib,←sum_filter,sum_mul]
        _ ≤ _ := add_le_add (ih (by omega)) (by
          rw [mul_comm (c (j+1)-c j)]
          exact mul_le_mul_of_nonneg_right (tail j hlt) (sub_nonneg.mpr cm))
  simpa only [sum_congr rfl (fun p hp => congrArg (weight p * ·)
    (min_eq_left (pointwise n le_rfl p hp (covers p hp))))] using partialSum n le_rfl

/-- The same restricted prime set and the same scale τ are used at every depth. -/
def Valid (P : Finset ℕ) (τ y b : ℝ) : Prop :=
  ∀ M : ℝ, 0<M → τ*y ≤ log M → ((candidates M P).card:ℝ)/M ≤ b

theorem initial {P : Finset ℕ} {τ y : ℝ} (hτ : 1≤τ) (hy : 0≤y) :
    Valid P τ y (0.622+32*exp (-y)) := by
  intro M hM hlog
  have yl : y ≤ log M := (le_mul_of_one_le_left hy hτ).trans hlog
  have h := exp_le_exp.mpr (neg_le_neg yl)
  rw [exp_neg,exp_log hM] at h
  exact (initial_density hM P).trans (by linarith [show 32/M = 32*M⁻¹ by ring])

noncomputable def weight (τ : ℝ) (p : ℕ) : ℝ := (log p/p)/τ

/-- One full mesh step follows from the exact squarefree recursion and
explicit mass bounds for the entire interval and its open tails. -/
theorem step {P : Finset ℕ} {τ y full : ℝ} {c t U : ℕ → ℝ} (n : ℕ)
    (prime : ∀p∈P,p.Prime) (hτ : 1≤τ) (hy : 0<y) (hc : 0≤c 0)
    (mono : ∀ i<n, c i ≤ c (i+1))
    (hfull : ∑ p∈P, weight τ p ≤ full)
    (tail : ∀ i<n, ∑ p∈P.filter (fun (p : ℕ) => τ*t i < log p), weight τ p ≤ U i)
    (child : ∀ i≤n, Valid P τ (y-t i) (c i))
    (covers : ∀ p∈P, log p ≤ τ*t n) :
    Valid P τ y ((c 0 * full + ∑ i∈range n, (c (i+1)-c i)*U i)/y) := by
  intro M hM hlog
  have τpos : 0<τ := by linarith
  have lm : 0<log M := (mul_pos τpos hy).trans_le hlog
  have large : 1<M := by rwa [←log_pos_iff hM.le] 
  let v (p : ℕ) := ((candidates (M/p) P).card:ℝ)/(M/p)
  have pw (p : ℕ) (hp : p∈P) : 0<(p:ℝ) := by exact_mod_cast (prime p hp).pos
  have nonneg (p : ℕ) (hp : p∈P) : 0 ≤ weight τ p :=
    div_nonneg (div_nonneg (log_nonneg (by exact_mod_cast (prime p hp).one_le)) (pw p hp).le) τpos.le
  have locals (i : ℕ) (hi : i≤n) (p : ℕ) (hp : p∈P) (h : log p ≤ τ * t i) : v p ≤ c i := by
    apply child i hi _ (div_pos hM (pw p hp))
    rw [log_div hM.ne' (pw p hp).ne']
    linarith [mul_sub τ y (t i)]
  have charge := tail_envelope (t:=fun i => τ*t i) n nonneg hc mono hfull tail locals covers
  have recursion := log_recursion large P prime
  change ((candidates M P).card:ℝ)/M ≤ (1/log M)*(∑ p∈P,(log p/p) * v p) at recursion
  have factor : ∑ p∈P,(log p/p)*v p = (∑ p∈P,weight τ p*v p)*τ := by
    rw [sum_mul]
    apply sum_congr rfl
    intro p _
    unfold weight
    field_simp
  rw [factor] at recursion
  have den : 0≤((candidates M P).card:ℝ)/M := by positivity
  have left : ((candidates M P).card:ℝ)/M * log M ≤ (∑ p∈P,weight τ p*v p)*τ := by
    rw [one_div, ←div_eq_inv_mul] at recursion
    exact (le_div_iff₀ lm).mp recursion
  apply (le_div_iff₀ hy).mpr
  apply (mul_le_mul_iff_left₀ τpos).mp
  calc
    _ = ((candidates M P).card:ℝ)/M*(τ*y) := by ring
    _ ≤ ((candidates M P).card:ℝ)/M*log M := mul_le_mul_of_nonneg_left hlog den
    _ ≤ _ := left
    _ ≤ _ := mul_le_mul_of_nonneg_right charge τpos.le

end LegendreP2.DyadicSmooth.Mesh
