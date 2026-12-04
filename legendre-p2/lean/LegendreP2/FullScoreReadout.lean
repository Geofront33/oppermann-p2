module

public import LegendreP2.NestedConclusion

@[expose] public section

namespace LegendreP2.FullScore
open Finset NestedConclusion NestedModel

/-- For the square interval itself, the squarefree deduction works already
at log-height 2500. The threshold applies to real log-height. -/
theorem inSquare_of_actual {C : ℝ} (hd : Cutpoints.Dusart56 C)
    {n : ℕ} (hn : 2≤n) (hl : 2500≤L n) (margin : 0.000001 ≤ actual n) : InSquare n :=
  NestedConclusion.inSquare_of_actual_from_2500 hd hn hl margin

end LegendreP2.FullScore
