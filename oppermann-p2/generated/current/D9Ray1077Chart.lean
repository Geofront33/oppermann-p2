import D9Ray1230Assembly
import PivotRectangleSupport

/-! The same chart reads the actual coefficient and certifies the
nonempty-column masks before coprimality is imposed. -/

namespace OppermannP2.D9Ray1077Chart

open Finset
open TentTailCount (logReference cutoff)
open LegendreP2.DyadicPrimeMass (Theta4)
open D9Ray1230Assembly (Chart ChartSpec admissibleTerminal exists_chart_at nonemptyCuts)
open ShiftedExceptional1230 (boundary)
open ShiftedTailTransport (Cuts tailColsAt columnTestAt testsAt)
open ScoreSievePhysicalPackets (columnWord)
open PivotRectangleSupport (RetainsTests exists_retained_cuts coefficient_eq)
open scoped Classical

noncomputable section

private def merge {n : ℕ} (empty : Cuts n true) (other : Cuts n false) : Cuts n true where
  upper c := if columnWord n c = [] then empty.upper c else other.upper c
  lower c := if columnWord n c = [] then empty.lower c else other.lower c
  upperFit c := by split <;> first | exact empty.upperFit c | exact other.upperFit c
  lowerFit c := by split <;> first | exact empty.lowerFit c | exact other.lowerFit c

theorem exists_chart_with_tests {n : ℕ} {terminal : ℕ → ℤ} (theta : Theta4)
    (height : 124 ≤ logReference n) (large : 3 ≤ cutoff n) (choices : admissibleTerminal n terminal) :
    ∃ chart : Chart n, ChartSpec n terminal chart ∧
      ∀ k s, RetainsTests n s boundary terminal k (nonemptyCuts (chart k s)) := by
  obtain ⟨old,read⟩ := exists_chart_at theta height large choices
  have localChart (k : LegendreP2.FullScore.Cell) (s : ℕ) :=
    exists_retained_cuts (boundary:=boundary) (terminal:=terminal) (k:=k) (s:=s) theta height large choices
  choose retained retainedSpec using localChart
  let chart : Chart n := fun k s => merge (old k s) (retained k s)
  have toNonempty {c : ℕ} {k : LegendreP2.FullScore.Cell}
      (hc : c ∈ tailColsAt n boundary terminal k true) (notEmpty : columnWord n c ≠ []) :
      c ∈ tailColsAt n boundary terminal k false :=
    mem_filter.mpr ⟨(mem_filter.mp hc).1,Or.inr notEmpty⟩
  have sameEmpty (c : ℕ) (k : LegendreP2.FullScore.Cell) (s m : ℕ) (empty : columnWord n c = []) :
      testsAt n s boundary terminal (chart k s) m c ↔ testsAt n s boundary terminal (old k s) m c := by
    simp only [testsAt,chart,merge,ite_eq_left empty]
  have sameOther (c : ℕ) (k : LegendreP2.FullScore.Cell) (s m : ℕ) (notEmpty : columnWord n c ≠ []) :
      testsAt n s boundary terminal (chart k s) m c ↔
        testsAt n s boundary terminal (retained k s) m c := by
    simp only [testsAt,chart,merge,ite_eq_right notEmpty]
  refine ⟨chart,?_,?_⟩
  · intro k s m hm c hc
    by_cases empty : columnWord n c = []
    · exact (read k s m hm c hc).trans (if_congr (and_congr_right fun _ => (sameEmpty c k s m empty).symm) rfl rfl)
    · have eq := coefficient_eq (retainedSpec k s) (show 1 ≤ logReference n by linarith only [height])
        (by norm_num [boundary]) large choices hm (toNonempty hc empty)
      exact eq.trans (if_congr (and_congr_right fun _ => (sameOther c k s m empty).symm) rfl rfl)
  · intro k s m hm c hc
    have notEmpty : columnWord n c ≠ [] := (mem_filter.mp hc).2.resolve_left Bool.false_ne_true
    exact (sameOther c k s m notEmpty).trans (retainedSpec k s m hm c hc)

#print axioms exists_chart_with_tests

end
end OppermannP2.D9Ray1077Chart
