import D9Ray1230Assembly
import PivotRectangleSupport
import D9Ray1077Assembly

/-! The same chart reads the actual coefficient and certifies the
nonempty-column masks before coprimality is imposed. -/

namespace OppermannP2.D9SplitChart

open Finset
open TentTailCount (logReference cutoff)
open LegendreP2.DyadicPrimeMass (Theta4)
open D9Ray1230Assembly (Chart admissibleTerminal nonemptyCuts)
open ShiftedActualProjection (coefficientAt)
open LegendreP2.FullScore (Cell)
open ShiftedExceptional1230 (fourierBoxes)
open ShiftedTailTransport (Cuts tailColsAt columnTestAt testsAt tailRowsAt orderWeight witnessedTailColsAt)
open ScoreSievePhysicalPackets (columnWord)
open PivotRectangleSupport (RetainsTests exists_retained_cuts coefficient_eq)
open scoped Classical

noncomputable section

/-- The existing coprime coefficient readout at a common physical split. -/
abbrev ChartSpec (n : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (chart : Chart n) : Prop :=
  ∀ k s, ∀ m∈tailRowsAt n b terminal k, ∀ c∈tailColsAt n b terminal k true,
    coefficientAt n s b terminal (m,c) =
      if m.Coprime c ∧ testsAt n s b terminal (chart k s) m c then
        HeadTailCoefficient.signedAxes n m c * (orderWeight n terminal m c).re else 0

def mainBoxes (n : ℕ) (b : ℝ) (terminal : ℕ → ℤ) : Finset Cell :=
  (fourierBoxes n b terminal).filter fun k => 4 ≤ k.2

theorem main_boxes_covered {n : ℕ} {b : ℝ} {terminal : ℕ → ℤ} :
    mainBoxes n b terminal ⊆ OccupiedSupport.boxesAt n 0 b terminal :=
  (filter_subset _ _).trans (filter_subset _ _)

theorem main_boxes_short {n : ℕ} {b : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    (hk : k ∈ mainBoxes n b terminal) : 4 ≤ k.2 :=
  (mem_filter.mp hk).2

def witnessedLow (n : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (k : Cell) : Finset ℕ :=
  D9Ray1077Assembly.lowColumns n (witnessedTailColsAt n b terminal k true)

theorem witnessed_low_subset (n : ℕ) (b : ℝ) (terminal : ℕ → ℤ) (k : Cell) :
    witnessedLow n b terminal k ⊆ witnessedTailColsAt n b terminal k true :=
  filter_subset _ _

private def merge {n : ℕ} (empty : Cuts n true) (other : Cuts n false) : Cuts n true where
  upper c := if columnWord n c = [] then empty.upper c else other.upper c
  lower c := if columnWord n c = [] then empty.lower c else other.lower c
  upperFit c := by split <;> first | exact empty.upperFit c | exact other.upperFit c
  lowerFit c := by split <;> first | exact empty.lowerFit c | exact other.lowerFit c

theorem exists_chart_with_tests {n : ℕ} {terminal : ℕ → ℤ} {b : ℝ} (theta : Theta4)
    (height : 124 ≤ logReference n) (bhi : b ≤ 0.467) (large : 3 ≤ cutoff n)
    (choices : admissibleTerminal n terminal) :
    ∃ chart : Chart n, ChartSpec n b terminal chart ∧
      ∀ k s, RetainsTests n s b terminal k (nonemptyCuts (chart k s)) := by
  have ordinaryChart (k : Cell) (s : ℕ) := ShiftedTailTransport.uniform_cuts_at
    (k:=k) (s:=s) (boundary:=b) (includeEmpty:=true) theta height bhi large choices
  choose old read using ordinaryChart
  have localChart (k : LegendreP2.FullScore.Cell) (s : ℕ) :=
    exists_retained_cuts (boundary:=b) (terminal:=terminal) (k:=k) (s:=s) theta height large choices
  choose retained retainedSpec using localChart
  let chart : Chart n := fun k s => merge (old k s) (retained k s)
  have toNonempty {c : ℕ} {k : LegendreP2.FullScore.Cell}
      (hc : c ∈ tailColsAt n b terminal k true) (notEmpty : columnWord n c ≠ []) :
      c ∈ tailColsAt n b terminal k false :=
    mem_filter.mpr ⟨(mem_filter.mp hc).1,Or.inr notEmpty⟩
  have sameEmpty (c : ℕ) (k : LegendreP2.FullScore.Cell) (s m : ℕ) (empty : columnWord n c = []) :
      testsAt n s b terminal (chart k s) m c ↔ testsAt n s b terminal (old k s) m c := by
    simp only [testsAt,chart,merge,ite_eq_left empty]
  have sameOther (c : ℕ) (k : LegendreP2.FullScore.Cell) (s m : ℕ) (notEmpty : columnWord n c ≠ []) :
      testsAt n s b terminal (chart k s) m c ↔
        testsAt n s b terminal (retained k s) m c := by
    simp only [testsAt,chart,merge,ite_eq_right notEmpty]
  refine ⟨chart,?_,?_⟩
  · intro k s m hm c hc
    by_cases empty : columnWord n c = []
    · exact (read k s m hm c hc).trans (if_congr (and_congr_right fun _ => (sameEmpty c k s m empty).symm) rfl rfl)
    · have eq := coefficient_eq (retainedSpec k s) (show 1 ≤ logReference n by linarith only [height])
        bhi large choices hm (toNonempty hc empty)
      exact eq.trans (if_congr (and_congr_right fun _ => (sameOther c k s m empty).symm) rfl rfl)
  · intro k s m hm c hc
    have notEmpty : columnWord n c ≠ [] := (mem_filter.mp hc).2.resolve_left Bool.false_ne_true
    exact (sameOther c k s m notEmpty).trans (retainedSpec k s m hm c hc)

#print axioms exists_chart_with_tests

end
end OppermannP2.D9SplitChart
