import OppermannP2.Analytic.AdaptiveReplay
import LegendreP2.SimdWords

namespace OppermannP2.AdaptivePackedMasks

open AdaptiveReplay LegendreP2.FiniteSieve.SimdWords

/-- A consecutive run of levels with the same proposed order. -/
structure Run where
  length : ℕ
  proposal : Option ℕ
  deriving DecidableEq

private def fallback (up : Bool) : Option ℕ := if up then some 0 else none

private def resolved (up : Bool) : Option ℕ → Option ℕ
  | none => fallback up
  | some k => some k

private def proposalFrom : List Run → ℕ → ℕ → Option ℕ
  | [], _, _ => none
  | r :: rest, first, j =>
      if j < first + r.length then r.proposal else proposalFrom rest (first + r.length) j

/-- Build the order proposals from consecutive runs. Missing trailing levels use the default. -/
def ordersFromRuns (data : ℕ → Bool → List Run) : Orders :=
  fun v up j => proposalFrom (data v up) 0 j

private def legalAt (v : ℕ) (up : Bool) (first : ℕ) : Option ℕ → Bool
  | none => true
  | some k => k < 18 && k * v ≤ first && up == (k % 2 == 0)

private def legalFrom (v : ℕ) (up : Bool) : List Run → ℕ → Bool
  | [], _ => true
  | r :: rest, first => legalAt v up first r.proposal && legalFrom v up rest (first + r.length)

/-- Verify legality at the first level of every run. It then holds throughout that run. -/
def legalRuns (v : ℕ) (up : Bool) (runs : List Run) : Bool := legalFrom v up runs 0

private theorem choose_proposal {v first j : ℕ} {up : Bool} {runs : List Run}
    (legal : legalFrom v up runs first = true) (inside : first ≤ j) :
    choose (fun _ _ _ => proposalFrom runs first j) v up j =
      resolved up (proposalFrom runs first j) := by
  induction runs generalizing first with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp legal
    by_cases here : j < first + r.length
    · rw [proposalFrom, ite_eq_left here]
      cases tag : r.proposal with
      | none => rfl
      | some k =>
        simp only [tag, legalAt, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at head
        have valid : k < 18 && k * v ≤ j && up == (k % 2 == 0) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          exact ⟨⟨head.1.1, head.1.2.trans inside⟩, head.2⟩
        simp only [choose, ite_eq_left valid, resolved]
    · rw [proposalFrom, ite_eq_right here]
      exact ih tail (le_of_not_gt here)

/-- Set every bit in lanes `first ≤ j < stop` by one shift. -/
def intervalMask (first stop : ℕ) : ℕ :=
  (2 ^ (width * (stop - first)) - 1) <<< (width * first)

theorem digit_intervalMask (first stop j : ℕ) :
    digit (intervalMask first stop) j = if first ≤ j ∧ j < stop then radix - 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  have bits :
      (digit (intervalMask first stop) j).testBit b =
        (decide (b < width) &&
         (decide (width * first ≤ width * j + b) &&
           decide (width * j + b - width * first < width * (stop - first)))) := by
    simp only [digit, radix, intervalMask, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  rw [bits]
  by_cases hb : b < width
  · by_cases lower : first ≤ j
    · have marked : width * first ≤ width * j + b := by unfold width at *; omega
      by_cases upper : j < stop
      · have within : width * j + b - width * first < width * (stop - first) := by
          unfold width at *
          omega
        simp [hb, lower, upper, marked, within, radix]
      · have outside : ¬ width * j + b - width * first < width * (stop - first) := by
          unfold width at *
          omega
        simp [hb, lower, upper, marked, outside]
    · have outside : ¬ width * first ≤ width * j + b := by unfold width at *; omega
      simp [hb, lower, outside]
  · by_cases inside : first ≤ j ∧ j < stop
    · simp [inside, hb, radix]
    · simp [inside, hb]

private def intervalWhen (chosen : Prop) [Decidable chosen] (first stop : ℕ) : ℕ :=
  if chosen then intervalMask first stop else 0

private theorem digit_intervalWhen (chosen : Prop) [Decidable chosen] (first stop j : ℕ) :
    digit (intervalWhen chosen first stop) j =
      if first ≤ j ∧ j < stop ∧ chosen then radix - 1 else 0 := by
  by_cases h : chosen
  · rw [intervalWhen, ite_eq_left h, digit_intervalMask]
    simp only [h, and_true]
  · simp [intervalWhen, h, digit]

private def maskFrom (columns : ℕ) (up : Bool) (wanted : Option ℕ) : List Run → ℕ → ℕ
  | [], first => intervalWhen (fallback up = wanted) first columns
  | r :: rest, first =>
      let next := first + r.length
      intervalWhen (resolved up r.proposal = wanted) first (min columns next) |||
        maskFrom columns up wanted rest next

/-- Select every lane with the requested legal order or with the lower sentinel. -/
def orderMask (columns : ℕ) (up : Bool) (wanted : Option ℕ) (runs : List Run) : ℕ :=
  maskFrom columns up wanted runs 0

private theorem digit_maskFrom (columns : ℕ) (up : Bool) (wanted : Option ℕ)
    (runs : List Run) (first j : ℕ) :
    digit (maskFrom columns up wanted runs first) j =
      if first ≤ j ∧ j < columns ∧ resolved up (proposalFrom runs first j) = wanted
      then radix - 1 else 0 := by
  induction runs generalizing first with
  | nil =>
    by_cases h : first ≤ j ∧ j < columns ∧ fallback up = wanted <;>
      simp [maskFrom, digit_intervalWhen, proposalFrom, resolved, h]
  | cons r rs ih =>
    simp only [maskFrom, digit_or, digit_intervalWhen, ih, lt_min_iff]
    by_cases lo : first ≤ j
    · by_cases hi : j < columns
      · by_cases here : j < first + r.length
        · simp [lo, hi, here, not_le_of_gt here, proposalFrom]
        · simp [lo, hi, here, le_of_not_gt here, proposalFrom]
      · simp [hi]
    · have also : ¬ first + r.length ≤ j := by omega
      simp [lo, also]

/-- Within a row, the lane is all ones exactly at the selected choice. -/
theorem digit_orderMask {data : ℕ → Bool → List Run} {columns v j : ℕ} {up : Bool}
    (legal : legalRuns v up (data v up) = true) (hi : j < columns) (wanted : Option ℕ) :
    digit (orderMask columns up wanted (data v up)) j =
      if choose (ordersFromRuns data) v up j = wanted then radix - 1 else 0 := by
  have selected := choose_proposal legal (Nat.zero_le j)
  change choose (ordersFromRuns data) v up j =
    resolved up (proposalFrom (data v up) 0 j) at selected
  rw [orderMask, digit_maskFrom, selected]
  simp [hi]

/-- No bit in a lane beyond the specified number of levels is set. -/
theorem digit_orderMask_outside {columns j : ℕ} (hi : columns ≤ j)
    (up : Bool) (wanted : Option ℕ) (runs : List Run) :
    digit (orderMask columns up wanted runs) j = 0 := by
  rw [orderMask, digit_maskFrom]
  simp [not_lt_of_ge hi]

/-- Applying an order mask keeps precisely the candidate lanes with that choice. -/
theorem digit_applyOrderMask {data : ℕ → Bool → List Run} {columns v j : ℕ} {up : Bool}
    (legal : legalRuns v up (data v up) = true) (hi : j < columns)
    (wanted : Option ℕ) (candidate : ℕ) :
    digit (candidate &&& orderMask columns up wanted (data v up)) j =
      if choose (ordersFromRuns data) v up j = wanted then digit candidate j else 0 := by
  rw [digit_and, digit_orderMask legal hi]
  split_ifs
  · change digit candidate j &&& (2 ^ width - 1) = digit candidate j
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (digit_lt ..)
  · exact Nat.and_zero _

end OppermannP2.AdaptivePackedMasks
