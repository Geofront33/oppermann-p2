import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Induction
import Mathlib.Tactic.Linarith

namespace OppermannP2.PrefixSplit

noncomputable section

/-- Take the shortest prefix that reaches the target, or the whole word. -/
def takeTo (target : ℝ) : List ℝ → List ℝ
  | [] => []
  | x :: xs => if target ≤ 0 then [] else x :: takeTo (target - x) xs

theorem takeTo_append_drop (target : ℝ) (xs : List ℝ) :
    takeTo target xs ++ xs.drop (takeTo target xs).length = xs := by
  induction xs generalizing target with
  | nil => simp [takeTo]
  | cons x xs ih =>
    by_cases h : target ≤ 0
    · simp [takeTo, h]
    · simp [takeTo, h, ih]

theorem takeTo_eq_take_length (target : ℝ) (xs : List ℝ) :
    takeTo target xs = xs.take (takeTo target xs).length := by
  have take := congrArg (List.take (takeTo target xs).length) (takeTo_append_drop target xs)
  simpa only [List.take_left] using take

theorem takeTo_below_append {target : ℝ} {r s : List ℝ}
    (nonneg : ∀ x ∈ r, 0 ≤ x) (below : r.sum < target) :
    takeTo target (r ++ s) = r ++ takeTo (target - r.sum) s := by
  induction r generalizing target with
  | nil => simp
  | cons x xs ih =>
    have sumNonneg : 0 ≤ (x :: xs).sum := List.sum_nonneg nonneg
    have openLevel := not_le_of_gt (sumNonneg.trans_lt below)
    have tailBelow : xs.sum < target - x := by
      simp only [List.sum_cons] at below
      linarith
    have recurse := ih (fun y hy => nonneg y (List.mem_cons_of_mem x hy)) tailBelow
    simp only [List.cons_append, takeTo, ite_eq_right openLevel, recurse, List.sum_cons]
    rw [show target - x - xs.sum = target - (x + xs.sum) by linarith]

theorem takeTo_above_append {target : ℝ} {r s : List ℝ} (above : target ≤ r.sum) :
    takeTo target (r ++ s) = takeTo target r := by
  induction r generalizing target with
  | nil =>
    simp only [List.sum_nil] at above
    cases s <;> simp [takeTo, above]
  | cons x xs ih =>
    by_cases stop : target ≤ 0
    · simp [takeTo, stop]
    · have tailAbove : target - x ≤ xs.sum := by
        simp only [List.sum_cons] at above
        linarith
      simp [takeTo, stop, ih tailAbove]

/-- A recovered pair passes the selector exactly by the two local cases. -/
theorem prefix_eq_iff {target : ℝ} {r s : List ℝ}
    (nonneg : ∀ x ∈ r, 0 ≤ x) :
    takeTo target (r ++ s) = r ↔
      (r.sum < target ∧ s = []) ∨
        (r = [] ∧ target ≤ 0) ∨
        (∃ pre x, r = pre ++ [x] ∧ pre.sum < target ∧ target ≤ r.sum) := by
  constructor
  · intro selected
    by_cases below : r.sum < target
    · rw [takeTo_below_append nonneg below] at selected
      refine Or.inl ⟨below, ?_⟩
      have empty : takeTo (target - r.sum) s = [] := by
        exact List.append_cancel_left (selected.trans (List.append_nil _).symm)
      cases s with
      | nil => rfl
      | cons q qs => simp [takeTo, not_le_of_gt (sub_pos.mpr below)] at empty
    · cases r using List.reverseRecOn with
      | nil =>
        exact Or.inr (Or.inl ⟨rfl, by simpa using le_of_not_gt below⟩)
      | append_singleton pre x =>
        refine Or.inr (Or.inr ⟨pre, x, rfl, ?_, le_of_not_gt below⟩)
        by_contra! notBelow
        rw [List.append_assoc, takeTo_above_append notBelow] at selected
        have length := congrArg List.length selected
        have prefixLength : (takeTo target pre).length ≤ pre.length := by
          have full := congrArg List.length (takeTo_append_drop target pre)
          simp only [List.length_append] at full
          omega
        simp only [List.length_append, List.length_cons, List.length_nil] at length
        omega
  · rintro (⟨below, rfl⟩ | ⟨rfl, stop⟩ | ⟨pre, x, rfl, below, above⟩)
    · simpa only [List.append_nil, takeTo] using (takeTo_below_append (s := []) nonneg below)
    · cases s <;> simp [takeTo, stop]
    · have preNonneg : ∀ t ∈ pre, 0 ≤ t :=
        fun t ht => nonneg t (List.mem_append_left _ ht)
      have openLevel := not_le_of_gt (sub_pos.mpr below)
      have close : target - pre.sum - x ≤ 0 := by
        simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero] at above
        linarith
      have empty : takeTo (target - pre.sum - x) s = [] := by
        cases s <;> simp [takeTo, close]
      rw [List.append_assoc, takeTo_below_append preNonneg below]
      simp [takeTo, openLevel, empty]

theorem reaches_of_ne (target : ℝ) (xs : List ℝ) (hne : takeTo target xs ≠ xs) :
    target ≤ (takeTo target xs).sum := by
  induction xs generalizing target with
  | nil => simp [takeTo] at hne
  | cons x xs ih =>
    by_cases h : target ≤ 0
    · simp [takeTo, h]
    · have ht : takeTo (target - x) xs ≠ xs := by
        intro e
        apply hne
        simp [takeTo, h, e]
      have reached := ih (target - x) ht
      simp only [takeTo, ite_eq_right h, List.sum_cons]
      linarith

theorem sum_le_add_cap {target cap : ℝ} (capNonneg : 0 ≤ cap)
    (xs : List ℝ) (small : ∀ x ∈ xs, x ≤ cap) :
    (takeTo target xs).sum ≤ max 0 target + cap := by
  induction xs generalizing target with
  | nil => simp only [takeTo, List.sum_nil]; linarith [le_max_left (0 : ℝ) target]
  | cons x xs ih =>
    by_cases stop : target ≤ 0
    · simp [takeTo, stop, capNonneg]
    · by_cases tailStop : target - x ≤ 0
      · have leCap := small x (by simp)
        cases xs with
        | nil =>
          simp [takeTo, stop, max_eq_right (le_of_not_ge stop)]
          linarith
        | cons y ys =>
          simp [takeTo, stop, tailStop, max_eq_right (le_of_not_ge stop)]
          linarith
      · have ht := ih (target := target - x) (fun y hy => small y (by simp [hy]))
        rw [max_eq_right (le_of_not_ge tailStop)] at ht
        simp [takeTo, stop, max_eq_right (le_of_not_ge stop)]
        linarith

/-- A descending word with letters at most twice the target has short prefix
at most twice the target. The stopping rule has no exceptional factor order. -/
theorem sum_le_two_target {target : ℝ} (positive : 0 < target) (xs : List ℝ)
    (descending : xs.Pairwise (· ≥ ·)) (small : ∀ x ∈ xs, x ≤ 2 * target) :
    (takeTo target xs).sum ≤ 2 * target := by
  cases xs with
  | nil => simpa [takeTo] using (le_of_lt (show 0 < 2 * target by linarith))
  | cons x xs =>
    have notStop := not_le_of_gt positive
    by_cases large : target ≤ x
    · have tailStop : target - x ≤ 0 := sub_nonpos.mpr large
      have empty : takeTo (target - x) xs = [] := by
        cases xs <;> simp [takeTo, tailStop]
      simpa [takeTo, notStop, empty] using small x (by simp)
    · have later : ∀ y ∈ xs, y ≤ target := by
        intro y hy
        exact ((List.pairwise_cons.mp descending).1 y hy).trans (le_of_not_ge large)
      have bound := sum_le_add_cap (target := target - x) positive.le xs later
      rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge large))] at bound
      simp [takeTo, notStop]
      linarith

theorem sum_le_three_halves_of_three {target : ℝ} (positive : 0 < target)
    (xs : List ℝ) (descending : xs.Pairwise (· ≥ ·))
    (three : 3 ≤ (takeTo target xs).length) :
    (takeTo target xs).sum ≤ 3 * target / 2 := by
  cases xs with
  | nil => simp [takeTo] at three
  | cons x tail =>
    have openFirst := not_le_of_gt positive
    cases tail with
    | nil => simp [takeTo, openFirst] at three
    | cons y rest =>
      have openSecond : ¬ target - x ≤ 0 := by
        intro h
        simp [takeTo, openFirst, h] at three
      have openThird : ¬ target - x - y ≤ 0 := by
        intro h
        cases rest <;> simp [takeTo, openFirst, openSecond, h] at three
      have hyx := (List.pairwise_cons.mp descending).1 y (by simp)
      have hy : y ≤ target / 2 := by
        linarith [lt_of_not_ge openThird]
      have small : ∀ t ∈ rest, t ≤ target / 2 := by
        intro t ht
        exact ((List.pairwise_cons.mp (List.pairwise_cons.mp descending).2).1 t ht).trans hy
      have tailBound := sum_le_add_cap (target := target - x - y)
        (show 0 ≤ target / 2 by linarith) rest small
      rw [max_eq_right (le_of_not_ge openThird)] at tailBound
      simp [takeTo, openFirst, openSecond]
      linarith

/-- The unit increment of the common shift envelope needs one comparison. -/
theorem shiftedMax_difference (cdf : ℤ → ℝ) (rank prefixCost suffix level : ℤ) :
    cdf (max rank (prefixCost + suffix) - level) -
        cdf (max rank (prefixCost - 1 + suffix) - level) =
      if rank < prefixCost + suffix then
        cdf (prefixCost + suffix - level) - cdf (prefixCost - 1 + suffix - level)
      else 0 := by
  by_cases h : rank < prefixCost + suffix
  · have previous : rank ≤ prefixCost - 1 + suffix := by omega
    simp [h, max_eq_right h.le, max_eq_right previous]
  · have now : prefixCost + suffix ≤ rank := le_of_not_gt h
    have previous : prefixCost - 1 + suffix ≤ rank := by omega
    simp [h, max_eq_left now, max_eq_left previous]

#print axioms takeTo_append_drop
#print axioms reaches_of_ne
#print axioms sum_le_two_target
#print axioms sum_le_three_halves_of_three
#print axioms shiftedMax_difference

end
end OppermannP2.PrefixSplit
