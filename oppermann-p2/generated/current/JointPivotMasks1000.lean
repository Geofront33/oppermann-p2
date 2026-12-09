import JointPivotPhysical1000
import D9NonemptyIdentity1077
import D9SplitFold

/-! The harmonic estimates consume the same retained tests as the
identity fold, including pairs with a common divisor. -/
namespace OppermannP2.JointPivotMasks1000

open Finset Real
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open TentTailCount (logReference cutoff)
open TailHeight (height2 height2_log)
open ShiftedTailTransport (tailColsAt tailRowsAt testsAt payoffAt label)
open HeadTailPhysicalCuts (suffixMode)
open D9Ray1230Assembly (Chart nonemptyCuts admissibleTerminal)
open D9NonemptyIdentity1077 (group)
open D9SplitFold (nonemptyColumns columns_witnessed)
open JointPivotPhysical1000 (NearRow)
open JointPivotPhysical1077 (areaLoss)
open JointPivotPhysical1000 (boundary shortLoss)
open scoped Classical

noncomputable section

def passingRows (n s : ℕ) (terminal : ℕ → ℤ) (x : Cell) (chart : Chart n) (g : Bool×Bool) : Finset ℕ :=
  (tailRowsAt n boundary terminal x).filter fun d =>
    ∃ c ∈ group n (nonemptyColumns n boundary terminal x) g, testsAt n s boundary terminal (chart x s) d c

theorem rows_subset (n s : ℕ) (terminal : ℕ → ℤ) (x : Cell) (chart : Chart n) (g : Bool×Bool) :
    passingRows n s terminal x chart g ⊆ tailRowsAt n boundary terminal x :=
  filter_subset _ _

theorem inactive {n A B s : ℕ} {terminal : ℕ → ℤ} {x : Cell} (chart : Chart n) (g : Bool×Bool)
    {d c : ℕ} (hd : d ∈ tailRowsAt n boundary terminal x) (outside : d ∉ passingRows n s terminal x chart g)
    (hc : c ∈ group n (nonemptyColumns n boundary terminal x) g) :
    payoffAt n A B s boundary terminal (chart x s) d c = 0 := by
  unfold payoffAt
  apply ite_eq_right
  intro passed
  exact outside (mem_filter.mpr ⟨hd,c,hc,passed⟩)

theorem read_rows {n s : ℕ} {terminal : ℕ → ℤ} {x : Cell} {k l : ℕ}
    (height : 1000 ≤ height2 n) (large : 3 ≤ cutoff n) (choices : admissibleTerminal n terminal)
    (chart : Chart n) (retained : PivotRectangleSupport.RetainsTests n s boundary terminal x
      (nonemptyCuts (chart x s))) (g : Bool×Bool)
    (shortLo : (k:ℝ) ≤ shortLoss g.2 (height2 n) x.2)
    (shortHi : shortLoss g.2 (height2 n) x.2 ≤ (k:ℝ)+1)
    (areaLo : (l:ℝ) ≤ areaLoss (height2 n) x) (areaHi : areaLoss (height2 n) x ≤ (l:ℝ)+1) :
    ∀ d ∈ passingRows n s terminal x chart g,
      ∃ c rest, suffixMode n c = g.2 ∧ NearRow n d c (height2 n) x k l rest := by
  intro d hd
  obtain ⟨rowMem,c,col,pass⟩ := mem_filter.mp hd
  have frame := mem_filter.mp col
  have cs : c ∈ tailColsAt n boundary terminal x false :=
    (mem_inter.mp (columns_witnessed frame.1)).1
  have mode : suffixMode n c = g.2 := congrArg Prod.snd frame.2
  obtain ⟨rest,data⟩ := JointPivotPhysical1000.passing_near_row retained height (height2_log n).symm
    large choices rowMem cs pass (by rwa [mode]) (by rwa [mode]) areaLo areaHi
  exact ⟨c,rest,mode,data⟩

#print axioms inactive
#print axioms read_rows

end
end OppermannP2.JointPivotMasks1000
