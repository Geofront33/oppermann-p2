import ShiftedTailTransport
import TiedFoldSupport

/-! Restrict the Möbius expansion of the actual projected tail before
charging the quotient discrepancy. -/

namespace OppermannP2.ShiftedTailTransport

open Finset
open TentTailCount (reference cutoff)
open LegendreP2.FullScore (Cell)
open ScoreSievePhysicalAxes (ordinarySet)
open ScoreSieveCoprime EulerScoreLaw
open ScoreSievePhysicalPackets (columnWord)
open ShiftedActualProjection (coefficientAt shortCoordinatesAt longCoordinatesAt sum_on_witnessed_columns_at)
open HeadTailFoldWheel (empty_column_common_keys tail_common_keys)
open private short_read_at long_read_at piece_eq_folded_on_at from ShiftedTailTransport
open scoped Classical

noncomputable section

theorem piece_eq_tied_folds_on_at {n A B s : ℕ} {terminal : ℕ → ℤ}
    {k : Cell} {boundary : ℝ} {includeEmpty : Bool} {columns : Finset ℕ}
    (subset : columns ⊆ tailColsAt n boundary terminal k includeEmpty)
    (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (C : Cuts n includeEmpty)
    (read : ∀ m ∈ tailRowsAt n boundary terminal k,
      ∀ c ∈ tailColsAt n boundary terminal k includeEmpty,
        coefficientAt n s boundary terminal (m,c) =
          if m.Coprime c ∧ testsAt n s boundary terminal C m c then
            HeadTailCoefficient.signedAxes n m c * (orderWeight n terminal m c).re else 0) :
    (∑ m ∈ tailRowsAt n boundary terminal k, ∑ c ∈ columns,
      coefficientAt n s boundary terminal (m,c) * ScoreSieveOddTent.discrepancy (B-A) A (m*c)) =
      ∑ e ∈ (((range (2*2^k.2+1)).filter eligible).filter tiedEligible).filter Squarefree,
        (ArithmeticFunction.moebius e:ℝ) *
          ∑ a ∈ dividedAxis (tailRowsAt n boundary terminal k) e,
            ∑ b ∈ dividedAxis columns e,
              payoffAt n A B s boundary terminal C (e*a) (e*b) := by
  rw [piece_eq_folded_on_at subset large choices C read]
  refine (sum_folded_restrict_ties (terminal := terminal) _ _ _ _ ?_).trans ?_
  · intro m hm c hc nz
    have rowOK := (short_read_at large hm).1
    have colPos := (long_read_at large (subset hc)).1.1
    by_cases empty : columnWord n c = []
    · exact empty_column_common_keys rowOK colPos empty
    · exact tail_common_keys rowOK colPos choices (fun zero => nz (by simp [payoffAt,orderWeight,empty,zero]))
  · symm
    apply sum_subset (filter_subset _ _)
    intro e inside outside
    have noSquarefree : ¬ Squarefree e := fun h => outside (mem_filter.mpr ⟨inside,h⟩)
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree noSquarefree,Int.cast_zero,zero_mul]

theorem piece_eq_witnessed_tied_folds_at {n A B s : ℕ} {terminal : ℕ → ℤ}
    {k : Cell} {boundary : ℝ} {includeEmpty : Bool}
    (mono : OccupiedSupport.pairsAt n s boundary terminal ⊆ OccupiedSupport.pairsAt n 0 boundary terminal)
    (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (C : Cuts n includeEmpty)
    (read : ∀ m ∈ tailRowsAt n boundary terminal k, ∀ c ∈ tailColsAt n boundary terminal k includeEmpty,
      coefficientAt n s boundary terminal (m,c) =
        if m.Coprime c ∧ testsAt n s boundary terminal C m c then
          HeadTailCoefficient.signedAxes n m c * (orderWeight n terminal m c).re else 0) :
    pieceAt n A B s boundary terminal k includeEmpty =
      ∑ e ∈ (((range (2*2^k.2+1)).filter eligible).filter tiedEligible).filter Squarefree,
        (ArithmeticFunction.moebius e:ℝ) *
          ∑ a ∈ dividedAxis (tailRowsAt n boundary terminal k) e,
            ∑ b ∈ dividedAxis (witnessedTailColsAt n boundary terminal k includeEmpty) e,
              payoffAt n A B s boundary terminal C (e*a) (e*b) := by
  have projection := sum_on_witnessed_columns_at
    (pay := fun m c => ScoreSieveOddTent.discrepancy (B-A) A (m*c)) mono
    (show tailRowsAt n boundary terminal k ⊆ shortCoordinatesAt n boundary terminal k from filter_subset _ _)
    (show tailColsAt n boundary terminal k includeEmpty ⊆ longCoordinatesAt n boundary terminal k from filter_subset _ _)
  unfold pieceAt
  rw [←projection]
  exact piece_eq_tied_folds_on_at inter_subset_left large choices C read

#print axioms piece_eq_witnessed_tied_folds_at

end
end OppermannP2.ShiftedTailTransport
