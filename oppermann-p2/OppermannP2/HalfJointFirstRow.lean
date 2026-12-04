import OppermannP2.HalfJointFirstHard
import OppermannP2.HalfJointRow

/-! The first joint row with its independently replayed hard word. -/

namespace OppermannP2.HalfJoint

open LegendreP2

abbrev firstBase : ℕ := 445180651603
abbrev firstMarkCeiling : ℕ := 419334042101

theorem first_row_margin :
    grossWord firstBase 13128 12792 -
      (firstMarkCeiling + squareWords 13000 13128 16 12792 Grid.Q) = 2453151090 ∧
    firstMarkCeiling + squareWords 13000 13128 16 12792 Grid.Q <
      grossWord firstBase 13128 12792 := by
  decide +kernel

/-- A certified marked debit below the first row's ceiling completes both half tents. -/
theorem holdsAt_of_first_mark_bound {n marks : ℕ} (row : InFiniteScore 13000 13128 n)
    (mark : ∀ a, a=n^2 ∨ a=n*(n+1) →
      (Grid.Q:ℝ)/width n*(∑ m ∈ SievePointwise.halfSupport n a ((2:ℝ)^16),
        HalfGreaves.peakWeight n a m*Joint.marked (26256:ℕ) 12792 m)/12792
        ≤ marks)
    (positive : marks+squareWords 13000 13128 16 12792 Grid.Q <
      grossWord firstBase 13128 12792) : HoldsAt n := by
  have large : 511 ≤ n := by
    by_contra! small
    have cap := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
    exact (not_le_of_gt (by decide +kernel : (512:ℕ)^128 < 2^13000)) (row.1.trans cap)
  exact holdsAt_of_row_words large (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) row (fun a _ => PackedBase.first_rough_base large row a)
    mark positive

theorem holdsAt_of_first_marked_word {n : ℕ} (row : InFiniteScore 13000 13128 n)
    (mark : ∀ a, a=n^2 ∨ a=n*(n+1) →
      (Grid.Q:ℝ)/width n*(∑ m ∈ SievePointwise.halfSupport n a ((2:ℝ)^16),
        HalfGreaves.peakWeight n a m*Joint.marked (26256:ℕ) 12792 m)/12792
        ≤ firstMarkCeiling) : HoldsAt n :=
  holdsAt_of_first_mark_bound row mark first_row_margin.2

#print axioms first_row_margin
#print axioms holdsAt_of_first_marked_word

end OppermannP2.HalfJoint
