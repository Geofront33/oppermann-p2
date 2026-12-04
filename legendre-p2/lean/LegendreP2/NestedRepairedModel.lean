module

public import LegendreP2.NestedSmallMeans

@[expose] public section

namespace LegendreP2.NestedAssembly
open Finset NestedModel NestedQuadrature NestedConclusion
open scoped Classical
noncomputable section

def repairedLower (ce : ℝ) := c₀*Real.log (s₀-1)/s₀-0.00012*ce*(3/s₀)*Real.exp (2-s₀)

def repairedMark (co : ℝ) (n : ℕ) := 1.000001*(c₀*(∑ p∈marked n,(p:ℝ)⁻¹*qWeight (Real.log p/L n))+
  0.00012*co*(∑ p∈marked n,(p:ℝ)⁻¹*wWeight (Real.log p/L n)))

theorem repaired_marks_of_pointwise {n : ℕ} {co : ℝ}
    (h : ∀ p∈marked n, let x:=Real.log p/L n; Richert.unitCharge (y n) p * largeMean n p true ≤
        1.000001*(c₀*qWeight x+0.00012*co*wWeight x)) : marksMean n ≤ repairedMark co n := by
  calc
    _ ≤ ∑ p ∈ marked n, (1.000001*(c₀*qWeight (Real.log p/L n)+0.00012*co*wWeight (Real.log p/L n)))/(p:ℝ) :=
      sum_le_sum (fun p hp => div_le_div_of_nonneg_right (h p hp) (Nat.cast_nonneg p))
    _ = _ := by
      dsimp only [repairedMark]
      simp only [Finset.mul_sum,mul_add]
      rw [←Finset.sum_add_distrib]
      apply sum_congr rfl; intro p _; ring

private theorem damp_at_s : Real.exp (2-s₀) ≤ 0.08756 := by
  rw [show 2-s₀ = -(151/62:ℝ) by norm_num [s₀],Real.exp_neg,←one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  have h := Real.sum_le_exp_of_nonneg (x := (151/62:ℝ)) (by norm_num) 13
  norm_num [Finset.sum_range_succ,Nat.factorial_succ] at h
  linarith

private theorem marked_sums {C : ℝ} (hd : Cutpoints.Dusart56 C) {n : ℕ} (hl : 8900≤L n) :
    (∑ p∈marked n,(p:ℝ)⁻¹*qWeight (Real.log p/L n)) < 0.246150 ∧
    (∑ p∈marked n,(p:ℝ)⁻¹*wWeight (Real.log p/L n)) < 0.316605 :=
  full_prime_sums hd hl (marked n) (by
    intro p h; obtain ⟨hm,hz⟩ := mem_filter.mp h
    obtain ⟨hlt,hpr⟩ := Nat.mem_primesBelow.mp hm
    exact ⟨hpr,hz,(Nat.lt_ceil.mp hlt).le⟩)

/-- Checking both manuscript cross-term caps with the larger coefficient. -/
theorem repaired_caps {C co : ℝ} (hd : Cutpoints.Dusart56 C) {n : ℕ} (hl : 8900≤L n)
    (hc : 0≤co) (ho : co≤136) : c₀/3+co*0.00012 ≤ 1.204 ∧ repairedMark co n ≤ 0.883 := by
  have cu : c₀≤3.563 := gamma_upper.le
  have cp : 0≤c₀ := by dsimp [c₀]; positivity
  have h := marked_sums hd hl
  have q := (mul_le_mul_of_nonneg_left h.1.le cp).trans
    (mul_le_mul_of_nonneg_right cu (by norm_num : (0:ℝ)≤0.246150))
  have w := (mul_le_mul_of_nonneg_left h.2.le hc).trans
    (mul_le_mul_of_nonneg_right ho (by norm_num : (0:ℝ)≤0.316605))
  constructor
  · linarith only [ho,cu]
  · dsimp only [repairedMark]; linarith only [q,w]

/-- Positive normalized lower sieve minus the complete marked upper term,
with the same Euler constant on both terms of the difference. -/
theorem repaired_gap {C co ce : ℝ} (hd : Cutpoints.Dusart56 C) {n : ℕ} (hl : 8900≤L n)
    (hc : 0≤co) (ho : co≤136) (he : ce≤140) :
    0.0051923 ≤ (3-2.104)*repairedLower ce-repairedMark co n := by
  let A : ℝ := (3-2.104)/s₀
  let D : ℝ := (3-2.104)*(3/s₀)
  let q := ∑ p∈marked n,(p:ℝ)⁻¹*qWeight (Real.log p/L n)
  let w := ∑ p∈marked n,(p:ℝ)⁻¹*wWeight (Real.log p/L n)
  have h := marked_sums hd hl
  have qcap : q≤0.246150 := h.1.le
  have wcap : w≤0.316605 := h.2.le
  have lg := (MainTerm.log_bounds (213/62) (12341577/10000000) 2 25 (by norm_num)
    (by decide +kernel) (by decide +kernel)).1.le
  push_cast at lg
  have logs : 12341577/10000000≤Real.log (s₀-1) := by
    rw [show s₀-1=213/62 by norm_num [s₀]]; exact lg
  have a₀ : 0≤A := by norm_num [A,s₀]
  have d₀ : 0≤D := by norm_num [D,s₀]
  have f := sub_le_sub (mul_le_mul_of_nonneg_left logs a₀)
    (mul_le_mul_of_nonneg_left qcap (by norm_num : (0:ℝ)≤1.000001))
  have fg := mul_le_mul (show (3.562:ℝ)≤c₀ from gamma_lower) f
    (by norm_num [A,s₀]) (by dsimp [c₀]; positivity)
  have eloss := (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left damp_at_s (by norm_num : (0:ℝ)≤140))
  have oloss := (mul_le_mul_of_nonneg_left wcap hc).trans
    (mul_le_mul_of_nonneg_right ho (by norm_num : (0:ℝ)≤0.316605))
  have allLoss := add_le_add (mul_le_mul_of_nonneg_left eloss d₀)
    (mul_le_mul_of_nonneg_left oloss (by norm_num : (0:ℝ)≤1.000001))
  have combined := sub_le_sub fg (mul_le_mul_of_nonneg_left allLoss (by norm_num : (0:ℝ)≤0.00012))
  apply le_trans (b:=3.562*(A*(12341577/10000000)-1.000001*0.246150)-
    0.00012*(D*(140*0.08756)+1.000001*(136*0.316605))) (by norm_num [A,D,s₀])
  convert combined using 1
  dsimp only [A,D,repairedLower,repairedMark,q,w]; ring

/-- The upper small-sieve mass multiplies the positive lower-minus-marked gap.
Retaining this common factor reduces the worst combined truncation loss. -/
private theorem combine_gap {a b aL aU m : ℝ} (small : 0.998621≤aL ∧ aU≤1.001405)
    (bracket : aL≤1 ∧ 1≤aU) (high : b≤1.204) (gap : 0.0051923≤0.896*a-m) :
    0.002196 ≤ 0.896*(aU*a-(aU-aL)*b)-aU*m := by
  have g := mul_le_mul_of_nonneg_left gap (by linarith only [bracket.2] : 0≤aU)
  have bg := mul_le_mul_of_nonneg_left high (sub_nonneg.mpr (bracket.1.trans bracket.2))
  linarith only [g,bg,small.1,small.2]

/-- Revised coefficients from an ordinary linear-sieve estimate imply a
concrete lower bound on the actual main term, uniformly in n. -/
theorem repaired_main {C co ce : ℝ} (hd : Cutpoints.Dusart56 C) {n : ℕ} (hl : 8900≤L n)
    (hc : 0≤co) (ho : co≤136) (he : ce≤140)
    (lo : repairedLower ce ≤ largeMean n 1 false)
    (hi : largeMean n 1 true ≤ c₀/3+co*0.00012)
    (upper : ∀ p∈marked n, let x:=Real.log p/L n; Richert.unitCharge (y n) p * largeMean n p true ≤
        1.000001*(c₀*qWeight x+0.00012*co*wWeight x)) :
    0.002196*volume n ≤ combine n (main n) := by
  have small := certified_small_means hl
  have bounds := repaired_caps hd hl hc ho
  have model := repaired_gap hd hl hc ho he
  have marks := repaired_marks_of_pointwise upper
  have cg := combine_gap ⟨small.1.le,small.2.le⟩ (small_brackets n) (hi.trans bounds.1)
    (by linarith only [model,lo,marks] : 0.0051923 ≤ 0.896*largeMean n 1 false-marksMean n)
  rw [main_exact,mul_comm _ (volume n)]
  have vp : 0≤BlockSieve.V (sieving n) := (BlockSieve.V_pos (fun p hp => (Nat.mem_primesBelow.mp hp).2)).le
  simpa only [show 3-(b:ℝ)=0.896 by norm_num [b]] using
    mul_le_mul_of_nonneg_left cg (show 0≤volume n by dsimp only [volume]; positivity)

end
end LegendreP2.NestedAssembly
