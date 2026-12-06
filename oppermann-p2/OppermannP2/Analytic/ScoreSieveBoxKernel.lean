import OppermannP2.Analytic.ScoreSieveAdaptiveRectangle
import OppermannP2.Analytic.ScoreSieveFoldGeometry
import LegendreP2.Comparison

/-! Apply the analytic rectangle estimate to the kernels used by the score masks,
both on the original integer axes and after a common-divisor fold. -/

namespace OppermannP2.ScoreSieveOddTent

open Finset Real LegendreP2.Comparison ScoreSieveCoprime

noncomputable section

def kernel (windowSize A fold : ℕ) (m c : ℕ) : ℂ := discrepancy windowSize A (fold*(m*c))

/-- Swapping axes preserves the separated test norm. -/
theorem kernel_swap {windowSize A fold : ℕ} {I J : Finset ℕ} {S : ℝ}
    (h : Bounded J I (kernel windowSize A fold) S) : Bounded I J (kernel windowSize A fold) S := by
  intro a b ha hb
  have eq : (∑ m ∈ I, ∑ c ∈ J, a m*b c*kernel windowSize A fold m c) =
      ∑ c ∈ J, ∑ m ∈ I, b c*a m*kernel windowSize A fold c m := by
    rw [sum_comm]
    simp only [kernel, mul_comm (a _), Nat.mul_comm (_ : ℕ)]
  rw [eq]
  exact h b a hb ha

theorem kernel_adaptive {windowSize A fold T P : ℕ} (wide : 2 ≤ windowSize)
    (ePos : 0 < fold) (tp : 0 < T) (pp : 0 < P) {I J : Finset ℕ}
    (iBox : I ⊆ Ico T (2*T)) (jBox : J ⊆ Ico P (2*P))
    (fits : ∀ m ∈ I, ∀ c ∈ J, 0 < fold*(m*c) ∧ Odd (fold*(m*c)) ∧ fold*(m*c) ≤ A)
    {X B₁ C B₃ : ℝ} (xp : 0 < X) (lo : X/2 ≤ A) (hi : (A:ℝ)+2*halfRadius windowSize ≤ X)
    (oneNN : 0 ≤ B₁) (cNN : 0 ≤ C) (threeNN : 0 ≤ B₃)
    (diag : (T:ℝ)*P*T ≤ B₁^2)
    (bandwidth : X*((T:ℝ)*P)^4*P ≤ (halfRadius windowSize:ℝ)*C^6)
    (reciprocal : (fold:ℝ)*((T:ℝ)*P)^3*P ≤ X*B₃^2)
    (radius : fold=1 → 200*max B₁ (max ((9/8:ℝ)*C) B₃) ≤ halfRadius windowSize) :
    let B := max B₁ (max ((9/8:ℝ)*C) B₃)
    Bounded I J (kernel windowSize A fold)
      ((if fold=1 then 3.64*(B₁+B₃)+4.94*C else 4*(B₁+B₃)+16*C) + 50*sqrt (B*B₃)) := by
  intro B a b ha hb
  exact rectangle_adaptive wide ePos tp pp I J a b iBox jBox ha hb fits xp lo hi
    oneNN cNN threeNN diag bandwidth reciprocal radius

theorem kernel_folded {windowSize A T P e : ℕ} (wide : 2 ≤ windowSize)
    (large : 1 < e) (tp : 0 < T) (pp : 0 < P) {I J : Finset ℕ}
    (iBox : I ⊆ Ico T (2*T)) (jBox : J ⊆ Ico P (2*P))
    (fits : ∀ m ∈ I, ∀ c ∈ J, 0 < m*c ∧ Odd (m*c) ∧ m*c ≤ A)
    {X B₁ C B₃ s : ℝ} (xp : 0 < X) (lo : X/2 ≤ A) (hi : (A:ℝ)+2*halfRadius windowSize ≤ X)
    (oneNN : 0 ≤ B₁) (cNN : 0 ≤ C) (threeNN : 0 ≤ B₃)
    (diag : (T:ℝ)*P*T ≤ B₁^2)
    (bandwidth : X*((T:ℝ)*P)^4*P ≤ (halfRadius windowSize:ℝ)*C^6)
    (reciprocal : ((T:ℝ)*P)^3*P ≤ X*B₃^2)
    (sn : 0 ≤ s) (small : (e:ℝ)*s^2 ≤ 1)
    (iScaled : (quotientBase T e:ℝ) ≤ s*T) (jScaled : (quotientBase P e:ℝ) ≤ s*P) :
    let B := max B₁ (max ((9/8:ℝ)*C) B₃)
    Bounded (dividedAxis I e) (dividedAxis J e) (kernel windowSize A (e^2))
      ((sqrt s)^3*(4*(B₁+B₃)+16*C) + 50*(sqrt e*(sqrt s)^5)*sqrt (B*B₃)) := by
  intro B
  let scale := (sqrt s)^3
  let lagScale := (e:ℝ)*(sqrt s)^7
  let B' := max (scale*B₁) (max ((9/8:ℝ)*(scale*C)) (lagScale*B₃))
  have ep : 0 < e := by omega
  have foldPos : 0 < e^2 := pow_pos ep _
  have foldNontrivial : e^2 ≠ 1 := by
    have ep' := Nat.pow_le_pow_right ep (show 1 ≤ 2 by decide)
    rw [pow_one] at ep'
    omega
  have fits' (m : ℕ) (hm : m ∈ dividedAxis I e) (c : ℕ) (hc : c ∈ dividedAxis J e) :
      0 < e^2*(m*c) ∧ Odd (e^2*(m*c)) ∧ e^2*(m*c) ≤ A := by
    rw [show e^2*(m*c) = (e*m)*(e*c) by ring]
    exact fits _ ((mem_dividedAxis ep).mp hm) _ ((mem_dividedAxis ep).mp hc)
  obtain ⟨q₁,q₂,q₃⟩ := quotient_budgets (Nat.cast_nonneg T) (Nat.cast_nonneg P)
    (Nat.cast_nonneg (quotientBase T e)) (Nat.cast_nonneg (quotientBase P e))
    sn xp.le iScaled jScaled diag bandwidth (e:=(e:ℝ)) reciprocal
  have q₃' : ((e^2:ℕ):ℝ)*(((quotientBase T e:ℕ):ℝ)*quotientBase P e)^3*quotientBase P e ≤
      X*(lagScale*B₃)^2 := by exact_mod_cast q₃
  have estimate := kernel_adaptive wide foldPos (quotientBase_pos tp ep) (quotientBase_pos pp ep)
    (dividedAxis_box ep iBox) (dividedAxis_box ep jBox) fits' xp lo hi
    (show 0 ≤ scale*B₁ by dsimp [scale]; positivity)
    (show 0 ≤ scale*C by dsimp [scale]; positivity)
    (show 0 ≤ lagScale*B₃ by dsimp [lagScale]; positivity)
    q₁ q₂ q₃' (fun h => (foldNontrivial h).elim)
  dsimp only at estimate
  rw [ite_eq_right foldNontrivial] at estimate
  have interaction : sqrt (B'*(lagScale*B₃)) ≤ sqrt e*(sqrt s)^5*sqrt (B*B₃) :=
    (quotient_interaction sn (Nat.cast_nonneg e) threeNN small).2
  have lagLe : lagScale ≤ scale := by
    have eq : lagScale = ((e:ℝ)*s^2)*scale := by
      have root : (sqrt s)^2 = s := sq_sqrt sn
      dsimp only [lagScale, scale]
      nth_rewrite 2 [← root]
      ring
    rw [eq]
    exact mul_le_of_le_one_left (by dsimp [scale]; positivity) small
  intro a b ha hb
  apply (estimate a b ha hb).trans
  have interaction' := mul_le_mul_of_nonneg_left interaction (by norm_num : (0:ℝ) ≤ 50)
  have lag := mul_le_mul_of_nonneg_right lagLe threeNN
  change 4*(scale*B₁ + lagScale*B₃)+16*(scale*C) + 50*sqrt (B'*(lagScale*B₃)) ≤ _
  change _ ≤ scale*(4*(B₁+B₃)+16*C) + 50*(sqrt e*(sqrt s)^5)*sqrt (B*B₃)
  linarith only [interaction', lag]

#print axioms kernel_swap
#print axioms kernel_adaptive
#print axioms kernel_folded

end
end OppermannP2.ScoreSieveOddTent

namespace OppermannP2.ScoreSieveCoprime

open Finset ArithmeticFunction

noncomputable section

/-- The nonidentity folds that can contribute to a finite box. -/
def boxFolds (I J : Finset ℕ) (cap : ℕ) : Finset ℕ :=
  ((range (cap+1)).filter eligible).filter fun e =>
    1 < e ∧ (dividedAxis I e).Nonempty ∧ (dividedAxis J e).Nonempty

theorem mem_boxFolds {I J : Finset ℕ} {cap e : ℕ} (he : e ∈ boxFolds I J cap) :
    4001 ≤ e ∧ e.Coprime 210 ∧ (dividedAxis I e).Nonempty ∧ (dividedAxis J e).Nonempty := by
  obtain ⟨he,gt,hi,hj⟩ := mem_filter.mp he
  obtain ⟨_,wheel⟩ := mem_filter.mp he
  exact ⟨(wheel.resolve_left (ne_of_gt gt)).1,(wheel.resolve_left (ne_of_gt gt)).2,hi,hj⟩

theorem dividedAxis_one (I : Finset ℕ) : dividedAxis I 1 = I := by
  ext m
  rw [mem_dividedAxis Nat.one_pos, one_mul]

/-- Retain the identity contribution and bound each of the remaining common
divisors by its own rectangle price. -/
theorem folded_box_bound {terminal : ℕ → ℤ} (I J : Finset ℕ) {cap : ℕ} (capPos : 0 < cap)
    (rowBounds : ∀ m ∈ I, 0 < m ∧ m ≤ cap) (F : ℕ → ℕ → ℝ)
    (keys : ∀ m ∈ I, ∀ c ∈ J, F m c ≠ 0 → CommonKeys terminal m c)
    (cost : ℕ → ℝ)
    (bound : ∀ e ∈ boxFolds I J cap,
      |∑ a ∈ dividedAxis I e, ∑ b ∈ dividedAxis J e, F (e*a) (e*b)| ≤ cost e) :
    |∑ m ∈ I, ∑ c ∈ J, if m.Coprime c then F m c else 0| ≤
      |∑ m ∈ I, ∑ c ∈ J, F m c| + ∑ e ∈ boxFolds I J cap, cost e := by
  let W := (range (cap+1)).filter eligible
  let E := boxFolds I J cap
  let f (e : ℕ) := (moebius e:ℝ) * ∑ a ∈ dividedAxis I e, ∑ b ∈ dividedAxis J e, F (e*a) (e*b)
  have oneIn : 1 ∈ W := mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl rfl⟩
  have oneNot : 1 ∉ E := fun h => (show ¬1 < 1 by decide) (mem_filter.mp h).2.1
  have subset : insert 1 E ⊆ W := by
    intro e he
    rcases mem_insert.mp he with rfl | he
    · exact oneIn
    · exact (mem_filter.mp he).1
  have elsewhere (e : ℕ) (hw : e ∈ W) (he : e ∉ insert 1 E) : f e = 0 := by
    have ne : e ≠ 1 := fun eq => he (mem_insert.mpr (Or.inl eq))
    have large := ((mem_filter.mp hw).2.resolve_left ne).1
    have gt : 1 < e := by omega
    have bad : ¬ ((dividedAxis I e).Nonempty ∧ (dividedAxis J e).Nonempty) := fun both =>
      he (mem_insert_of_mem (mem_filter.mpr ⟨hw,gt,both⟩))
    by_cases rowNonempty : (dividedAxis I e).Nonempty
    · have colEmpty : dividedAxis J e = ∅ := not_nonempty_iff_eq_empty.mp (fun h => bad ⟨rowNonempty,h⟩)
      simp [f, colEmpty]
    · simp [f,not_nonempty_iff_eq_empty.mp rowNonempty]
  have decompose : (∑ e ∈ W, f e) = f 1 + ∑ e ∈ E, f e := by
    rw [← sum_subset subset elsewhere, sum_insert oneNot]
  have identity : f 1 = ∑ m ∈ I, ∑ c ∈ J, F m c := by
    simp [f, dividedAxis_one]
  rw [sum_folded I J cap rowBounds F keys]
  change |∑ e ∈ W, f e| ≤ _
  rw [decompose, identity]
  apply (abs_add_le ..).trans
  apply add_le_add_right
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro e he
  have mob : |(moebius e:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=e))
  dsimp only [f]
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) mob).trans (bound e he)

#print axioms folded_box_bound

end
end OppermannP2.ScoreSieveCoprime
