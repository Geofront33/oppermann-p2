module

public import LegendreP2.Elementary
public import LegendreP2.Bonferroni

@[expose] public section

namespace LegendreP2.PreSieve
open Finset

noncomputable section

def alternating (K J : ℕ) : ℝ := ∑ i ∈ range (J+1), (-1:ℝ)^i * K.choose i

private theorem adjacent (K J : ℕ) (hJ : Even J) :
    let I : ℝ := if K=0 then 1 else 0
    alternating K J - (K.choose J : ℝ) ≤ I ∧ I ≤ alternating K J := by
  cases K with
  | zero =>
    simp [alternating,Finset.sum_range_succ']
  | succ k =>
    have eqn : alternating (k+1) J = (-1:ℝ)^J * k.choose J := by
      unfold alternating
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := k) (m := J))
    have h : (k.choose J : ℝ) ≤ (k+1).choose J := by
      exact_mod_cast Nat.choose_le_choose J (Nat.le_succ k)
    simp [eqn, hJ.neg_one_pow, h]

def actualU (B : Finset ℕ) (n J : ℕ) : ℝ :=
  ∑ i ∈ range (J+1), (-1:ℝ)^i * primeSubsetCount B n i

def actualZ (B : Finset ℕ) (n J : ℕ) : ℝ := primeSubsetCount B n J

def indicator (B : Finset ℕ) (n : ℕ) : ℝ :=
  if (B.filter (· ∣ n)).card = 0 then 1 else 0

theorem indicator_eq_rough (B : Finset ℕ) (n : ℕ) [Decidable (BlockSieve.Rough B n)] :
    indicator B n = if BlockSieve.Rough B n then 1 else 0 := by
  have h : (B.filter (· ∣ n)).card = 0 ↔ BlockSieve.Rough B n := by
    simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, BlockSieve.Rough]
  by_cases hb : BlockSieve.Rough B n
  · simp only [indicator, if_pos hb, if_pos (h.mpr hb)]
  · simp only [indicator, if_neg hb, if_neg (h.not.mpr hb)]

theorem actual_bounds (B : Finset ℕ) (n J : ℕ) (hB : ∀ p ∈ B, p.Prime) (hJ : Even J) :
    0 ≤ actualZ B n J ∧ actualU B n J - actualZ B n J ≤ indicator B n ∧
    indicator B n ≤ actualU B n J := by
  refine ⟨Nat.cast_nonneg _, ?_⟩
  simpa only [actualU,actualZ,indicator,primeSubsetCount_eq_choose B n _ hB,alternating] using
    adjacent ((B.filter (· ∣ n)).card) J hJ

theorem joint_bounds (B P : Finset ℕ) (n J : ℕ) (hB : ∀ p ∈ B, p.Prime)
    (hJ : Even J) {lower upper : ℝ}
    (hl : lower ≤ indicator P n) (hu : indicator P n ≤ upper) :
    actualU B n J * lower - actualZ B n J * upper ≤ indicator B n * indicator P n ∧
    indicator B n * indicator P n ≤ actualU B n J * upper := by
  obtain ⟨hz, hlo, hup⟩ := actual_bounds B n J hB hJ
  have zeroI (S : Finset ℕ) : 0 ≤ indicator S n := by unfold indicator; split <;> norm_num
  have hU := (zeroI B).trans hup
  constructor
  · calc
      _ ≤ actualU B n J * indicator P n - actualZ B n J * indicator P n :=
        sub_le_sub (mul_le_mul_of_nonneg_left hl hU) (mul_le_mul_of_nonneg_left hu hz)
      _ = (actualU B n J - actualZ B n J) * indicator P n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlo (zeroI P)
  · exact (mul_le_mul_of_nonneg_right hup (zeroI P)).trans (mul_le_mul_of_nonneg_left hu hU)

def mass (B T : Finset ℕ) (w : ℕ → ℝ) :=
  (∏ p ∈ T, w p) * ∏ p ∈ B \ T, (1-w p)

def expect (B : Finset ℕ) (w : ℕ → ℝ) (f : Finset ℕ → ℝ) :=
  ∑ T ∈ B.powerset, mass B T w * f T

/-- Probability that every member of S is selected in the finite independent model. -/
theorem marginal {B S : Finset ℕ} (hS : S ⊆ B) (w : ℕ → ℝ) :
    expect B w (fun T => if S ⊆ T then 1 else 0) = ∏ p ∈ S, w p := by
  classical
  let f := fun p => if p ∈ S then 0 else 1-w p
  calc
    _ = ∑ T ∈ B.powerset, (∏ p ∈ T, w p) * ∏ p ∈ B \ T, f p := by
      apply Finset.sum_congr rfl
      intro T _
      by_cases sub : S ⊆ T
      · simp only [sub,if_true,mul_one,mass]
        congr 1
        apply Finset.prod_congr rfl
        intro p hp
        have hn : p ∉ S := fun h => (Finset.mem_sdiff.mp hp).2 (sub h)
        simp [f,hn]
      · obtain ⟨p, hp, hn⟩ := Finset.not_subset.mp sub
        have hmem := Finset.mem_sdiff.mpr ⟨hS hp,hn⟩
        have hz : (∏ q ∈ B \ T, f q) = 0 := Finset.prod_eq_zero hmem (by simp [f,hp])
        simp [sub,hz]
    _ = ∏ p ∈ B, (w p+f p) := (Finset.prod_add w f B).symm
    _ = ∏ p ∈ S, (w p+f p) := (Finset.prod_subset hS (fun i _ hi => by simp [f,hi])).symm
    _ = _ := Finset.prod_congr rfl (fun i hi => by simp [f,hi])

theorem prob_total (B : Finset ℕ) (w : ℕ → ℝ) : expect B w (fun _ => 1) = 1 := by
  simpa using marginal (B := B) (S := ∅) (by simp) w

/-- Expected number of selected subsets of cardinality j. -/
theorem choose_expect (B : Finset ℕ) (w : ℕ → ℝ) (j : ℕ) :
    expect B w (fun T => (T.card.choose j : ℝ)) = Elementary.e B w j := by
  classical
  have hc (T : Finset ℕ) (ht : T ⊆ B) :
      (T.card.choose j : ℝ) = ∑ S ∈ B.powersetCard j, if S ⊆ T then (1:ℝ) else 0 := by
    have hf : (B.powersetCard j).filter (fun S => S ⊆ T) = T.powersetCard j := by
      ext S
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans ht,h.2⟩,h.1⟩⟩
    rw [← Finset.sum_filter,hf]
    simp
  unfold expect Elementary.e
  calc
    _ = ∑ T ∈ B.powerset, ∑ S ∈ B.powersetCard j,
        mass B T w * (if S ⊆ T then 1 else 0) := by
      apply sum_congr rfl
      intro T ht
      dsimp only
      rw [hc T (Finset.mem_powerset.mp ht),Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro S hs
      exact marginal (Finset.mem_powersetCard.mp hs).1 w

theorem factorial_bound {B : Finset ℕ} (w : ℕ → ℝ) (hw : ∀ p ∈ B, 0 ≤ w p ∧ w p ≤ 1) (j : ℕ) :
    (j.factorial : ℝ) * Elementary.e B w j ≤ (∑ p ∈ B, w p)^j := by
  induction j with
  | zero => simp [Elementary.e]
  | succ j ih =>
    have h := (Elementary.adjacent_bounds B w j hw).2
    have hs : 0 ≤ ∑ p ∈ B, w p := sum_nonneg fun p hp => (hw p hp).1
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
    calc
      _ = (j.factorial:ℝ) * (((j+1:ℕ):ℝ) * Elementary.e B w (j+1)) := by ring
      _ ≤ (j.factorial:ℝ) * ((∑ p ∈ B, w p) * Elementary.e B w j) :=
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = ((j.factorial:ℝ) * Elementary.e B w j) * (∑ p ∈ B, w p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ih hs

theorem model_bounds (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (J : ℕ) (hJ : Even J) :
    let w := fun p : ℕ => (p:ℝ)⁻¹
    let V := BlockSieve.V B
    let U := expect B w (fun T => alternating T.card J)
    let Z := expect B w (fun T => (T.card.choose J : ℝ))
    0 ≤ U-V ∧ U-V ≤ Z ∧ Z = BlockSieve.coeff B J ∧ Z ≤ (∑ p ∈ B, w p)^J / J.factorial := by
  classical
  dsimp only
  let w := fun p : ℕ => (p:ℝ)⁻¹
  have hw (p) (hp : p ∈ B) : 0 ≤ w p ∧ w p ≤ 1 := by
    refine ⟨by dsimp [w]; positivity,?_⟩
    exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast (hB p hp).one_lt)).le
  have hmass (T : Finset ℕ) (ht : T ∈ B.powerset) : 0 ≤ mass B T w :=
    mul_nonneg (prod_nonneg fun p hp => (hw p ((mem_powerset.mp ht) hp)).1)
      (prod_nonneg fun p hp => sub_nonneg.mpr (hw p (mem_sdiff.mp hp).1).2)
  have hnone : expect B w (fun T => if T.card=0 then 1 else 0) = BlockSieve.V B := by
    unfold expect
    simp [mass,BlockSieve.V,w]
  have hlow := sum_le_sum (s := B.powerset) (fun T ht =>
    mul_le_mul_of_nonneg_left (adjacent T.card J hJ).1 (hmass T ht))
  have hhi := sum_le_sum (s := B.powerset) (fun T ht =>
    mul_le_mul_of_nonneg_left (adjacent T.card J hJ).2 (hmass T ht))
  have hZE := choose_expect B w J
  have hb := factorial_bound w hw J
  have hfac : 0 < (J.factorial:ℝ) := by exact_mod_cast J.factorial_pos
  rw [mul_comm] at hb
  change 0 ≤ expect B w (fun T => alternating T.card J) - BlockSieve.V B ∧ _
  refine ⟨sub_nonneg.mpr ?_, ?_, hZE.trans (Elementary.coeff_eq B J).symm, ?_⟩
  · rw [← hnone]
    exact hhi
  · simp only [mul_sub,Finset.sum_sub_distrib] at hlow
    rw [← hnone]
    change _ ≤ ∑ T ∈ B.powerset, mass B T w * (T.card.choose J : ℝ)
    unfold expect
    linarith only [hlow]
  · rw [hZE]
    exact (le_div_iff₀ hfac).mpr hb

end
end LegendreP2.PreSieve
