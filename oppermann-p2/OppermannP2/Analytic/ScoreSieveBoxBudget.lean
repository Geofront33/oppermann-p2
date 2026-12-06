import OppermannP2.Analytic.ScoreSieveDyadicKernel

/-! Collect the identity fold and all nonempty common-divisor folds of a
single occupied dyadic box. -/

namespace OppermannP2.ScoreSieveDyadicBudget

open Finset Real LegendreP2.FullScore LegendreP2.Comparison
open ScoreSieveOddTent ScoreSieveCoprime

noncomputable section

private theorem mask_sum {windowSize A e : ℕ} (I J : Finset ℕ) (mask : ℕ → ℕ → ℝ) {S : ℝ}
    (h : Bounded I J (fun m c => (mask (e*m) (e*c):ℂ)*kernel windowSize A (e^2) m c) S) :
    |∑ m ∈ I, ∑ c ∈ J, mask (e*m) (e*c)*discrepancy windowSize A ((e*m)*(e*c))| ≤ S := by
  have sum := h (fun _ => 1) (fun _ => 1) (by simp) (by simp)
  have scale (m c : ℕ) : e^2*(m*c) = (e*m)*(e*c) := by ring
  simp only [kernel, scale, one_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_eq_abs] at sum
  exact sum

theorem crossed_box {windowSize A : ℕ} (wide : 2 ≤ windowSize)
    {X : ℝ} (xp : 0 < X) (hL : 1430 ≤ log X) (lo : X/2 ≤ A)
    (hi : (A:ℝ)+2*halfRadius windowSize ≤ X) (hr : 0.4851*sqrt X ≤ halfRadius windowSize)
    {K : Finset Cell} (g : Footprint X K) {k : Cell} (hk : k ∈ K) {I J : Finset ℕ}
    (iBox : I ⊆ Ico (2^k.1) (2*(2^k.1))) (jBox : J ⊆ Ico (2^k.2) (2*(2^k.2)))
    (iOdd : ∀ m ∈ I, Odd m) (jOdd : ∀ c ∈ J, Odd c)
    (large : X^(0.02:ℝ) ≤ ((2^min k.1 k.2 : ℕ):ℝ))
    {terminal : ℕ → ℤ} (mask : ℕ → ℕ → ℝ)
    (keys : ∀ m ∈ I, ∀ c ∈ J, mask m c ≠ 0 → CommonKeys terminal m c)
    {cost : ℝ} (costNN : 0 ≤ cost)
    (plain : ∀ {S : ℝ}, Bounded I J (kernel windowSize A 1) S →
      Bounded I J (fun m c => (mask m c:ℂ)*kernel windowSize A 1 m c) (cost*S))
    (folded : ∀ e ∈ boxFolds I J (2*(2^k.1)), ∀ {S : ℝ},
      Bounded (dividedAxis I e) (dividedAxis J e) (kernel windowSize A (e^2)) S →
      Bounded (dividedAxis I e) (dividedAxis J e)
        (fun m c => (mask (e*m) (e*c):ℂ)*kernel windowSize A (e^2) m c) (cost*S)) :
    |∑ m ∈ I, ∑ c ∈ J, if m.Coprime c then mask m c*discrepancy windowSize A (m*c) else 0| ≤
      cost*(unfoldedPrice X (halfRadius windowSize) k + foldedPrice X (halfRadius windowSize) k) := by
  let r : ℝ := halfRadius windowSize
  let cap : ℕ := 2*(2^k.1)
  let F (m c : ℕ) := mask m c*discrepancy windowSize A (m*c)
  let E := boxFolds I J cap
  have rp : 0 < r := (mul_pos (by norm_num) (sqrt_pos.mpr xp)).trans_le hr
  have identity := plain (unfolded_kernel wide xp hL lo hi hr g hk iBox jBox iOdd jOdd)
  have identityBound : |∑ m ∈ I, ∑ c ∈ J, F m c| ≤ cost*unfoldedPrice X r k := by
    simpa only [F, one_mul, one_pow] using mask_sum (e:=1) I J mask
      (by simpa only [one_mul,one_pow] using identity)
  have price e (he : e ∈ E) : |∑ a ∈ dividedAxis I e, ∑ b ∈ dividedAxis J e, F (e*a) (e*b)| ≤
      cost*foldPrice X r k e :=
    mask_sum _ _ mask (folded e he (folded_kernel wide xp hL lo hi hr g hk iBox jBox iOdd jOdd he))
  have rowBounds m (hm : m ∈ I) : 0 < m ∧ m ≤ cap := by
    obtain ⟨lower,upper⟩ := mem_Ico.mp (iBox hm)
    exact ⟨(by positivity : 0 < (2:ℕ)^k.1).trans_le lower,upper.le⟩
  have nnKeys m hm c hc (h : F m c ≠ 0) : CommonKeys terminal m c :=
    keys m hm c hc (fun zero => h (by simp [F,zero]))
  have all := folded_box_bound I J (cap:=cap) (by dsimp [cap]; positivity) rowBounds F nnKeys
    (fun e => cost*foldPrice X r k e) price
  have multiple : 16 ∣ (2:ℕ)^min k.1 k.2 := large_dyadic_multiple_sixteen xp hL large
  have wheel e (he : e ∈ E) : 3998 ≤ e ∧ e.Coprime 210 := by
    obtain ⟨big,coprime,_,_⟩ := mem_boxFolds he
    exact ⟨(by decide : 3998 ≤ 4001).trans big,coprime⟩
  have addFold := folded_price_sum_le xp hL rp k large multiple E wheel (foldPrice X r k)
    (fun _ _ => le_rfl)
  have bound : (∑ e ∈ E, cost*foldPrice X r k e) ≤ cost*foldedPrice X r k := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left addFold costNN
  calc
    _ ≤ _ := all
    _ ≤ _ := add_le_add identityBound bound
    _ = _ := by rw [mul_add]

#print axioms crossed_box

theorem below_box {windowSize A : ℕ} (wide : 2 ≤ windowSize)
    {X : ℝ} (xp : 0 < X) (hL : 1430 ≤ log X) (lo : X/2 ≤ A)
    (hi : (A:ℝ)+2*halfRadius windowSize ≤ X) (hr : 0.4851*sqrt X ≤ halfRadius windowSize)
    {K : Finset Cell} (g : Footprint X K) {k : Cell} (hk : k ∈ K) {I J : Finset ℕ}
    (iBox : I ⊆ Ico (2^k.1) (2*(2^k.1))) (jBox : J ⊆ Ico (2^k.2) (2*(2^k.2)))
    (iOdd : ∀ m ∈ I, Odd m) (jOdd : ∀ c ∈ J, Odd c)
    (mask : ℕ → ℕ → ℝ) {cost : ℝ}
    (plain : ∀ {S : ℝ}, Bounded I J (kernel windowSize A 1) S →
      Bounded I J (fun m c => (mask m c:ℂ)*kernel windowSize A 1 m c) (cost*S)) :
    |∑ m ∈ I, ∑ c ∈ J, mask m c*discrepancy windowSize A (m*c)| ≤
      cost*unfoldedPrice X (halfRadius windowSize) k := by
  have estimate := plain (unfolded_kernel wide xp hL lo hi hr g hk iBox jBox iOdd jOdd)
  simpa only [one_mul,one_pow] using mask_sum (e:=1) I J mask
    (by simpa only [one_mul,one_pow] using estimate)

theorem tiny_box {windowSize A : ℕ} (wide : 2 ≤ windowSize)
    {X : ℝ} (xp : 0 < X) (hL : 1430 ≤ log X) (lo : X/2 ≤ A)
    {K : Finset Cell} (g : Footprint X K) {k : Cell} (hk : k ∈ K) {I J : Finset ℕ}
    (iBox : I ⊆ Ico (2^k.1) (2*(2^k.1))) (jBox : J ⊆ Ico (2^k.2) (2*(2^k.2)))
    (iOdd : ∀ m ∈ I, Odd m) (jOdd : ∀ c ∈ J, Odd c)
    (mask : ℕ → ℕ → ℝ) (coeff : ∀ m ∈ I, ∀ c ∈ J, |mask m c| ≤ 1) :
    |∑ m ∈ I, ∑ c ∈ J, if m.Coprime c then mask m c*discrepancy windowSize A (m*c) else 0| ≤
      area k := by
  have fits := odd_box_fits xp hL lo g hk iBox jBox iOdd jOdd
  have one (m : ℕ) (hm : m ∈ I) (c : ℕ) (hc : c ∈ J) :
      |if m.Coprime c then mask m c*discrepancy windowSize A (m*c) else 0| ≤ 1 := by
    split
    · obtain ⟨pos,odd,cap⟩ := fits m hm c hc
      rw [abs_mul]
      have h := (abs_discrepancy_le wide odd pos cap).trans (min_le_left ..)
      exact (mul_le_mul (coeff m hm c hc) h (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · simp
  have ci : (I.card:ℝ) ≤ LegendreP2.FullScore.row k := by
    have h := card_le_card iBox
    rw [Nat.card_Ico, show 2*(2^k.1:ℕ) - (2^k.1:ℕ) = 2^k.1 by omega] at h
    rw [LegendreP2.FullScore.row]
    exact_mod_cast h
  have cj : (J.card:ℝ) ≤ LegendreP2.FullScore.col k := by
    have h := card_le_card jBox
    rw [Nat.card_Ico, show 2*(2^k.2:ℕ) - (2^k.2:ℕ) = 2^k.2 by omega] at h
    rw [LegendreP2.FullScore.col]
    exact_mod_cast h
  calc
    _ ≤ ∑ m ∈ I, ∑ c ∈ J,
        |if m.Coprime c then mask m c*discrepancy windowSize A (m*c) else 0| :=
      (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs ..)
    _ ≤ ∑ _ ∈ I, ∑ _ ∈ J, (1:ℝ) := sum_le_sum fun m hm => sum_le_sum fun c hc => one m hm c hc
    _ ≤ _ := by
      rw [area_eq]
      simpa only [sum_const,nsmul_eq_mul,mul_one] using
        mul_le_mul ci cj (Nat.cast_nonneg _) (by unfold LegendreP2.FullScore.row; positivity)

#print axioms below_box
#print axioms tiny_box

end
end OppermannP2.ScoreSieveDyadicBudget
