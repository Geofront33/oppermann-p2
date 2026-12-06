import OppermannP2.Analytic.ScoreSieveBoxKernel
import OppermannP2.Analytic.ScoreSieveDyadicBudgetPrices

/-! Relate the analytic rectangle to the scales of the occupied dyadic boxes. -/

namespace OppermannP2.ScoreSieveDyadicBudget

open Finset Real LegendreP2.FullScore LegendreP2.Comparison
open ScoreSieveOddTent

noncomputable section

theorem scales_in_order {X r : ℝ} (xp : 0 < X) (rp : 0 < r) (k : Cell)
    {T P : ℕ} (areaEq : (T:ℝ)*P = area k)
    (largeEq : (T:ℝ) = max (LegendreP2.FullScore.row k) (LegendreP2.FullScore.col k)) (smallEq : (P:ℝ) = min (LegendreP2.FullScore.row k) (LegendreP2.FullScore.col k)) :
    0 ≤ positiveScale X r k ∧ (T:ℝ)*P*T = (diagonalScale k)^2 ∧
      X*((T:ℝ)*P)^4*P = r*(positiveScale X r k)^6 ∧
      ((T:ℝ)*P)^3*P = X*(reciprocalScale X k)^2 := by
  have areaNN : 0 ≤ area k := by unfold area; positivity
  have smallNN : 0 ≤ min (LegendreP2.FullScore.row k) (LegendreP2.FullScore.col k) := by unfold LegendreP2.FullScore.row LegendreP2.FullScore.col; positivity
  have largeNN : 0 ≤ max (LegendreP2.FullScore.row k) (LegendreP2.FullScore.col k) := by unfold LegendreP2.FullScore.row LegendreP2.FullScore.col; positivity
  rw [areaEq,largeEq,smallEq]
  refine ⟨by unfold positiveScale; positivity,?_,?_,?_⟩
  · rw [diagonalScale, sq_sqrt (mul_nonneg areaNN largeNN)]
  · unfold positiveScale
    rw [← rpow_mul_natCast (by positivity), show (1/6:ℝ)*(6:ℕ) = 1 by norm_num, rpow_one]
    field_simp
  · unfold reciprocalScale
    rw [sq_sqrt (by positivity)]
    field_simp

theorem scales_of_row_large {X r : ℝ} (xp : 0 < X) (rp : 0 < r) (k : Cell)
    (h : k.2 ≤ k.1) :
    let T : ℕ := 2^k.1
    let P : ℕ := 2^k.2
    0 ≤ positiveScale X r k ∧ (T:ℝ)*P*T = (diagonalScale k)^2 ∧
      X*((T:ℝ)*P)^4*P = r*(positiveScale X r k)^6 ∧
      ((T:ℝ)*P)^3*P = X*(reciprocalScale X k)^2 := by
  have order : LegendreP2.FullScore.col k ≤ LegendreP2.FullScore.row k := pow_le_pow_right₀ (by norm_num) h
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using scales_in_order xp rp k
    (T:=2^k.1) (P:=2^k.2) (by simp [area_eq,LegendreP2.FullScore.row,LegendreP2.FullScore.col])
    (by rw [max_eq_left order]; simp [LegendreP2.FullScore.row])
    (by rw [min_eq_right order]; simp [LegendreP2.FullScore.col])

theorem scales_of_column_large {X r : ℝ} (xp : 0 < X) (rp : 0 < r) (k : Cell)
    (h : k.1 ≤ k.2) :
    let T : ℕ := 2^k.2
    let P : ℕ := 2^k.1
    0 ≤ positiveScale X r k ∧ (T:ℝ)*P*T = (diagonalScale k)^2 ∧
      X*((T:ℝ)*P)^4*P = r*(positiveScale X r k)^6 ∧
      ((T:ℝ)*P)^3*P = X*(reciprocalScale X k)^2 := by
  have order : LegendreP2.FullScore.row k ≤ LegendreP2.FullScore.col k := pow_le_pow_right₀ (by norm_num) h
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using scales_in_order xp rp k
    (T:=2^k.2) (P:=2^k.1) (by simp [area_eq,LegendreP2.FullScore.row,LegendreP2.FullScore.col,mul_comm])
    (by rw [max_eq_right order]; simp [LegendreP2.FullScore.col])
    (by rw [min_eq_left order]; simp [LegendreP2.FullScore.row])

/-- The kernel is defined on the full odd rectangle over any occupied cell;
the geometry of its witness controls even those pairs rejected by the masks. -/
theorem odd_box_fits {X : ℝ} {A : ℕ} (xp : 0 < X) (hL : 1430 ≤ log X) (lo : X/2 ≤ A)
    {K : Finset Cell} (g : Footprint X K) {k : Cell} (hk : k ∈ K) {I J : Finset ℕ}
    (iBox : I ⊆ Ico (2^k.1) (2*(2^k.1))) (jBox : J ⊆ Ico (2^k.2) (2*(2^k.2)))
    (iOdd : ∀ m ∈ I, Odd m) (jOdd : ∀ c ∈ J, Odd c) :
    ∀ m ∈ I, ∀ c ∈ J, 0 < m*c ∧ Odd (m*c) ∧ m*c ≤ A := by
  have grow : (8:ℝ) ≤ X ^ (1-gross) := by
    rw [rpow_def_of_pos xp]
    apply le_trans _ (add_one_le_exp _)
    have h := mul_le_mul_of_nonneg_right hL (show 0 ≤ 1-gross by norm_num)
    norm_num [gross] at h ⊢
    linarith only [h]
  have grid : 4*area k ≤ X/2 := by
    have h := mul_le_mul (g.total k hk) grow (by norm_num) (rpow_nonneg xp.le gross)
    rw [← rpow_add xp, show gross+(1-gross) = (1:ℝ) by ring, rpow_one] at h
    linarith only [h]
  intro m hm c hc
  obtain ⟨ml,mu⟩ := mem_Ico.mp (iBox hm)
  obtain ⟨cl,cu⟩ := mem_Ico.mp (jBox hc)
  have mBound : (m:ℝ) ≤ 2*LegendreP2.FullScore.row k := by simpa only [LegendreP2.FullScore.row, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using
    (Nat.cast_le.mpr mu.le : (m:ℝ) ≤ ((2*(2^k.1):ℕ):ℝ))
  have cBound : (c:ℝ) ≤ 2*LegendreP2.FullScore.col k := by simpa only [LegendreP2.FullScore.col, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using
    (Nat.cast_le.mpr cu.le : (c:ℝ) ≤ ((2*(2^k.2):ℕ):ℝ))
  have bound : (m:ℝ)*c ≤ 4*area k := by
    rw [area_eq]
    exact (mul_le_mul mBound cBound (Nat.cast_nonneg _) (by unfold LegendreP2.FullScore.row; positivity)).trans_eq (by ring)
  have mc : (m:ℝ)*c ≤ A := bound.trans (grid.trans lo)
  exact ⟨mul_pos ((by positivity : 0 < (2:ℕ)^k.1).trans_le ml)
    ((by positivity : 0 < (2:ℕ)^k.2).trans_le cl), (iOdd m hm).mul (jOdd c hc), by
      exact_mod_cast mc⟩

private theorem balance_le_interaction (X r : ℝ) (k : Cell) (nn : 0 ≤ positiveScale X r k) :
    balanceScale X r k ≤ interactionScale X r k := by
  unfold balanceScale interactionScale
  exact max_le_max le_rfl (max_le_max (mul_le_mul_of_nonneg_right (by norm_num) nn) le_rfl)

private theorem radius_covers_scale {X r : ℝ} (xp : 0 < X) (hL : 1430 ≤ log X)
    (hr : 0.4851 * sqrt X ≤ r) {K : Finset Cell} (g : Footprint X K) {k : Cell} (hk : k ∈ K)
    (nn : 0 ≤ positiveScale X r k) : 200*balanceScale X r k ≤ r := by
  have he : (1024:ℝ) ≤ exp 10 := by
    have one : (2:ℝ) ≤ exp 1 := by
      have h := add_one_le_exp (1:ℝ)
      norm_num at h
      exact h
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) one 10
    rw [← exp_nat_mul] at h
    norm_num at h ⊢
    exact h
  have gain : (1024:ℝ) ≤ X ^ (1/2-beta) := by
    rw [rpow_def_of_pos xp]
    apply he.trans (exp_le_exp.mpr _)
    have h := mul_le_mul_of_nonneg_right hL (show 0 ≤ 1/2-beta by norm_num)
    norm_num [beta] at h ⊢
    linarith only [h]
  have bigger := mul_le_mul_of_nonneg_right gain (rpow_nonneg xp.le beta)
  rw [← rpow_add xp, show (1/2-beta)+beta = (1/2:ℝ) by ring, ← sqrt_eq_rpow] at bigger
  have scale := (balance_le_interaction X r k nn).trans (interaction_scale_le xp hL hr g hk)
  calc
    _ ≤ 200*(X^beta) := mul_le_mul_of_nonneg_left scale (by norm_num)
    _ ≤ 0.4851*sqrt X := by
      have h := mul_le_mul_of_nonneg_left bigger (by norm_num : (0:ℝ) ≤ 0.4851)
      linarith only [h,rpow_nonneg xp.le beta]
    _ ≤ r := hr

/-- The original axes use the uniform unfolded price. -/
theorem unfolded_kernel {windowSize A : ℕ} (wide : 2 ≤ windowSize)
    {X : ℝ} (xp : 0 < X) (hL : 1430 ≤ log X) (lo : X/2 ≤ A)
    (hi : (A:ℝ)+2*halfRadius windowSize ≤ X) (hr : 0.4851*sqrt X ≤ halfRadius windowSize)
    {K : Finset Cell} (g : Footprint X K) {k : Cell} (hk : k ∈ K) {I J : Finset ℕ}
    (iBox : I ⊆ Ico (2^k.1) (2*(2^k.1))) (jBox : J ⊆ Ico (2^k.2) (2*(2^k.2)))
    (iOdd : ∀ m ∈ I, Odd m) (jOdd : ∀ c ∈ J, Odd c) :
    Bounded I J (kernel windowSize A 1) (unfoldedPrice X (halfRadius windowSize) k) := by
  let r : ℝ := halfRadius windowSize
  have rp : 0 < r := (mul_pos (by norm_num) (sqrt_pos.mpr xp)).trans_le hr
  have pure := odd_box_fits xp hL lo g hk iBox jBox iOdd jOdd
  have ordered {T P : ℕ} (tp : 0 < T) (pp : 0 < P) {U V : Finset ℕ}
      (uBox : U ⊆ Ico T (2*T)) (vBox : V ⊆ Ico P (2*P))
      (fits : ∀ m ∈ U, ∀ c ∈ V, 0 < m*c ∧ Odd (m*c) ∧ m*c ≤ A)
      (nn : 0 ≤ positiveScale X r k) (h₁ : (T:ℝ)*P*T = (diagonalScale k)^2)
      (h₂ : X*((T:ℝ)*P)^4*P = r*(positiveScale X r k)^6)
      (h₃ : ((T:ℝ)*P)^3*P = X*(reciprocalScale X k)^2) :
      Bounded U V (kernel windowSize A 1) (unfoldedPrice X r k) := by
    have h₃' : ((1:ℕ):ℝ)*((T:ℝ)*P)^3*P ≤ X*(reciprocalScale X k)^2 := by simpa using h₃.le
    have h := kernel_adaptive wide Nat.one_pos tp pp uBox vBox
      (by simpa only [one_mul] using fits) xp lo hi
      (sqrt_nonneg _) nn (sqrt_nonneg _) h₁.le h₂.le h₃'
      (fun _ => radius_covers_scale xp hL hr g hk nn)
    intro a b ha hb
    exact (h a b ha hb).trans (unfoldedPrice_le_of_adaptive xp rp k)
  rcases le_total k.2 k.1 with h | h
  · obtain ⟨nn,h₁,h₂,h₃⟩ := scales_of_row_large xp rp k h
    exact ordered (by positivity) (by positivity) iBox jBox pure nn h₁ h₂ h₃
  · obtain ⟨nn,h₁,h₂,h₃⟩ := scales_of_column_large xp rp k h
    apply kernel_swap
    exact ordered (by positivity) (by positivity) jBox iBox
      (fun c hc m hm => by simpa only [Nat.mul_comm c m] using pure m hm c hc) nn h₁ h₂ h₃

def foldPrice (X r : ℝ) (k : Cell) (e : ℕ) : ℝ :=
  let P : ℕ := 2 ^ min k.1 k.2
  ((if e ≤ P / 16 then (1.1:ℝ) else 2.83)*(e:ℝ)^(-(3/2):ℝ)) *
    (4*(diagonalScale k+1.415*reciprocalScale X k)+16*positiveScale X r k) +
  (5.7*(e:ℝ)^(-(2:ℝ)))*((50*1.19)*sqrt (interactionScale X r k*reciprocalScale X k))

private theorem fold_price_dominates (X r : ℝ) (k : Cell) (e : ℕ) {s : ℝ}
    (nn : 0 ≤ positiveScale X r k)
    (main : (sqrt s)^3 ≤ (if e ≤ 2^min k.1 k.2 / 16 then (1.1:ℝ) else 2.83)*(e:ℝ)^(-(3/2):ℝ))
    (corr : sqrt (e:ℝ)*(sqrt s)^5 ≤ 5.7*(e:ℝ)^(-(2:ℝ))) :
    (sqrt s)^3*(4*(diagonalScale k+reciprocalScale X k)+16*positiveScale X r k) +
      50*(sqrt (e:ℝ)*(sqrt s)^5)*sqrt (balanceScale X r k*reciprocalScale X k) ≤ foldPrice X r k e := by
  let b := reciprocalScale X k
  let d := 4*(diagonalScale k+b)+16*positiveScale X r k
  let d' := 4*(diagonalScale k+1.415*b)+16*positiveScale X r k
  let w := sqrt (balanceScale X r k*b)
  let w' := sqrt (interactionScale X r k*b)
  let principal := (if e ≤ 2^min k.1 k.2 / 16 then (1.1:ℝ) else 2.83)*(e:ℝ)^(-(3/2):ℝ)
  let lag := 5.7*(e:ℝ)^(-(2:ℝ))
  have bn : 0 ≤ b := sqrt_nonneg _
  have dn : 0 ≤ diagonalScale k := sqrt_nonneg _
  have d_le : d ≤ d' := by dsimp [d,d']; linarith only [bn]
  have w_le : w ≤ w' := sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (balance_le_interaction X r k nn) bn)
  have pn : 0 ≤ principal := by
    dsimp [principal]
    exact mul_nonneg (by split <;> norm_num) (rpow_nonneg (Nat.cast_nonneg e) _)
  have lagNN : 0 ≤ lag := by dsimp [lag]; positivity
  have part := mul_le_mul main d_le (by dsimp [d]; positivity) pn
  have tail := mul_le_mul corr w_le (sqrt_nonneg _) lagNN
  have residual := mul_le_mul_of_nonneg_left tail (by norm_num : (0:ℝ) ≤ 50)
  have widen : lag*(50*w') ≤ lag*((50*1.19)*w') := by
    apply mul_le_mul_of_nonneg_left _ lagNN
    linarith only [sqrt_nonneg (interactionScale X r k*b)]
  change _ ≤ principal*d' + lag*((50*1.19)*w')
  apply add_le_add part
  calc
    _ = 50*(sqrt (e:ℝ)*(sqrt s)^5*w) := by change 50*(sqrt (e:ℝ)*(sqrt s)^5)*w = _; ring
    _ ≤ 50*(lag*w') := residual
    _ = lag*(50*w') := by ring
    _ ≤ _ := widen

open ScoreSieveCoprime in
/-- The kernel on the two quotient axes with the price summed by the 210 wheel. -/
theorem folded_kernel {windowSize A : ℕ} (wide : 2 ≤ windowSize)
    {X : ℝ} (xp : 0 < X) (hL : 1430 ≤ log X) (lo : X/2 ≤ A)
    (hi : (A:ℝ)+2*halfRadius windowSize ≤ X) (hr : 0.4851*sqrt X ≤ halfRadius windowSize)
    {K : Finset Cell} (g : Footprint X K) {k : Cell} (hk : k ∈ K) {I J : Finset ℕ}
    (iBox : I ⊆ Ico (2^k.1) (2*(2^k.1))) (jBox : J ⊆ Ico (2^k.2) (2*(2^k.2)))
    (iOdd : ∀ m ∈ I, Odd m) (jOdd : ∀ c ∈ J, Odd c)
    {e cap : ℕ} (he : e ∈ boxFolds I J cap) :
    Bounded (dividedAxis I e) (dividedAxis J e) (kernel windowSize A (e^2))
      (foldPrice X (halfRadius windowSize) k e) := by
  let r : ℝ := halfRadius windowSize
  have rp : 0 < r := (mul_pos (by norm_num) (sqrt_pos.mpr xp)).trans_le hr
  have pure := odd_box_fits xp hL lo g hk iBox jBox iOdd jOdd
  obtain ⟨big,_,iNE,jNE⟩ := mem_boxFolds he
  have ordered {T P : ℕ} (minEq : min T P = 2^min k.1 k.2)
      (tp : 0 < T) (pp : 0 < P) {U V : Finset ℕ}
      (uBox : U ⊆ Ico T (2*T)) (vBox : V ⊆ Ico P (2*P))
      (uNE : (dividedAxis U e).Nonempty) (vNE : (dividedAxis V e).Nonempty)
      (fits : ∀ m ∈ U, ∀ c ∈ V, 0 < m*c ∧ Odd (m*c) ∧ m*c ≤ A)
      (nn : 0 ≤ positiveScale X r k) (h₁ : (T:ℝ)*P*T = (diagonalScale k)^2)
      (h₂ : X*((T:ℝ)*P)^4*P = r*(positiveScale X r k)^6)
      (h₃ : ((T:ℝ)*P)^3*P = X*(reciprocalScale X k)^2) :
      Bounded (dividedAxis U e) (dividedAxis V e) (kernel windowSize A (e^2)) (foldPrice X r k e) := by
    obtain ⟨sn,es,ts,ps,hs,hi'⟩ := fold_inflation tp pp big uBox vBox uNE vNE
    have h := kernel_folded wide (show 1 < e by omega) tp pp uBox vBox fits xp lo hi
      (sqrt_nonneg _) nn (sqrt_nonneg _) h₁.le h₂.le h₃.le sn es ts ps
    intro a b ha hb
    apply (h a b ha hb).trans
    apply fold_price_dominates X r k e nn _ hi'
    simpa only [minEq] using hs
  rcases le_total k.2 k.1 with h | h
  · obtain ⟨nn,h₁,h₂,h₃⟩ := scales_of_row_large xp rp k h
    apply ordered _ (by positivity) (by positivity) iBox jBox iNE jNE pure nn h₁ h₂ h₃
    rw [min_eq_right h, min_eq_right (Nat.pow_le_pow_right (by decide) h)]
  · obtain ⟨nn,h₁,h₂,h₃⟩ := scales_of_column_large xp rp k h
    apply kernel_swap
    apply ordered _ (by positivity) (by positivity) jBox iBox jNE iNE
      (fun c hc m hm => by simpa only [Nat.mul_comm c m] using pure m hm c hc) nn h₁ h₂ h₃
    rw [min_eq_left h, min_eq_right (Nat.pow_le_pow_right (by decide) h)]

#print axioms scales_in_order
#print axioms odd_box_fits
#print axioms unfolded_kernel
#print axioms folded_kernel

end
end OppermannP2.ScoreSieveDyadicBudget
