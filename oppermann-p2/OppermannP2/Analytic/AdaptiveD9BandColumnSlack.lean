import OppermannP2.Analytic.AdaptiveD9BandMarkerSlack

/-! Only the explicitly stored rectangles incur the full D5–D7 rounding
allowance. The early default in an unstored cell contributes at most one
unit to the outer product rounding. -/

namespace OppermannP2.BrunBudget

open Finset Real
open WeightedFirstMarkedData (Column)
open VariableD9MarkerBanks (cell)
open AdaptiveD9RepricedCells (Valid)
open AdaptiveD9VariableMarked (normWord)

set_option Elab.async false
set_option maxHeartbeats 0

theorem spatialSumSlack_tight {power : ℤ→ℕ} (least : ∀ m, ¬ PowerWord m 32 (power m-1))
    {Z a i : ℕ} (lo : 48 ≤ i) (col : Column)
    (density : ∀ r ∈ range col.modulusEnd, (cell col r).density ≤ unit)
    (shape : ∀ r ∈ range col.modulusEnd, Valid a i r (cell col r).method)
    {N : ℝ} (np : 0≤N) (norm : (normWord Z:ℝ)/unit≤N) :
    spatialSumSlack power Z i col ≤ (N*19)*((col.modulusEnd-col.early:ℕ):ℝ)+col.modulusEnd := by
  let live := fun r : ℕ => col.early ≤ r ∧ r < col.early+col.cells.size
  let rows := range col.modulusEnd
  let stored := rows.filter live
  have default (r : ℕ) (outside : ¬live r) : (cell col r).method=.early := by
    unfold cell
    by_cases early : r<col.early
    · rw [ite_eq_left early]
    · have end_ : col.cells.size ≤ r-col.early := by unfold live at outside; omega
      rw [ite_eq_right early,Array.getElem?_eq_none end_]
      rfl
  have charge (r : ℕ) (inside : r ∈ rows) :
      (normWord Z:ℝ)/unit*markedCellSlack power i r (cell col r).density (cell col r).method ≤
        if live r then N*19 else 0 := by
    by_cases listed : live r
    · rw [ite_eq_left listed]
      exact mul_le_mul norm (markedCellSlack_tight least lo (density r inside) (shape r inside))
        (by cases m : (cell col r).method <;>
          simp only [markedCellSlack,weightedD6Slack,weightedD7Slack] <;> positivity) np
    · rw [ite_eq_right listed,default r listed,markedCellSlack,mul_zero]
  have cap : stored.card ≤ col.modulusEnd-col.early := by
    have inside : stored ⊆ Ico col.early col.modulusEnd := fun r hr =>
      mem_Ico.mpr ⟨(mem_filter.mp hr).2.1,mem_range.mp (mem_filter.mp hr).1⟩
    have count := card_le_card inside
    simpa only [Nat.card_Ico] using count
  have count : (stored.card:ℝ) ≤ ((col.modulusEnd-col.early:ℕ):ℝ) := by exact_mod_cast cap
  have fees : (∑ r ∈ rows, if live r then N*19 else 0)= (stored.card:ℝ)*(N*19) := by
    rw [←sum_filter]
    simp only [stored,sum_const,nsmul_eq_mul]
  calc
    spatialSumSlack power Z i col ≤ (∑ r ∈ rows, (if live r then N*19 else 0))+col.modulusEnd := by
      unfold spatialSumSlack
      rw [sum_add_distrib]
      exact add_le_add (sum_le_sum charge) (by simp)
    _ ≤ _ := by
      rw [fees,mul_comm (stored.card:ℝ)]
      exact add_le_add_left (mul_le_mul_of_nonneg_left count (by positivity)) _

theorem columnSlack_tight {power : ℤ→ℕ} (least : ∀ m, ¬ PowerWord m 32 (power m-1))
    {Z a i error : ℕ} (ilo : 48 ≤ i) (col : Column)
    (density : ∀ r ∈ range col.modulusEnd, (cell col r).density ≤ unit)
    (shape : ∀ r ∈ range col.modulusEnd, Valid a i r (cell col r).method)
    {N E Y : ℝ} (np : 0≤N) (norm : (normWord Z:ℝ)/unit≤N)
    (err : ((unit+error:ℕ):ℝ)/unit≤E) (within : ((max Z (4*i):ℕ):ℝ)≤Y) :
    columnSlack power Z i error col Y ≤ Y*((N*19)*((col.modulusEnd-col.early:ℕ):ℝ)+col.modulusEnd+E+3) := by
  let U : ℝ := ((max Z (4*i):ℕ):ℝ)
  let W : ℝ := (N*19)*((col.modulusEnd-col.early:ℕ):ℝ)+col.modulusEnd
  have a : 0≤W := by unfold W; positivity
  have up : 0≤U := by unfold U; positivity
  have yp : 0≤Y := up.trans within
  have w := spatialSumSlack_tight least ilo col density shape np norm
  have wp : (Y-U)*spatialSumSlack power Z i col ≤ Y*W := by
    exact (mul_le_mul_of_nonneg_left w (sub_nonneg.mpr within)).trans
      (mul_le_mul_of_nonneg_right (sub_le_self Y up) a)
  have ep := mul_le_mul_of_nonneg_left (add_le_add_left err 3) yp
  unfold columnSlack
  dsimp only [U,W] at wp
  linarith only [wp,ep]

theorem spatialSumSlack_bound {power : ℤ→ℕ} (least : ∀ m, ¬ PowerWord m 32 (power m-1))
    {Z a i : ℕ} (lo : 48 ≤ i) (col : Column)
    (density : ∀ r ∈ range col.modulusEnd, (cell col r).density ≤ unit)
    (shape : ∀ r ∈ range col.modulusEnd, Valid a i r (cell col r).method)
    {N : ℝ} (np : 0≤N) (norm : (normWord Z:ℝ)/unit≤N) :
    spatialSumSlack power Z i col ≤ (N*33)*((col.modulusEnd-col.early:ℕ):ℝ)+col.modulusEnd := by
  refine (spatialSumSlack_tight least lo col density shape np norm).trans ?_
  gcongr; norm_num

theorem columnSlack_bound {power : ℤ→ℕ} (least : ∀ m, ¬ PowerWord m 32 (power m-1))
    {Z a i error : ℕ} (ilo : 48 ≤ i) (col : Column)
    (density : ∀ r ∈ range col.modulusEnd, (cell col r).density ≤ unit)
    (shape : ∀ r ∈ range col.modulusEnd, Valid a i r (cell col r).method)
    {N E Y : ℝ} (np : 0≤N) (norm : (normWord Z:ℝ)/unit≤N)
    (err : ((unit+error:ℕ):ℝ)/unit≤E) (within : ((max Z (4*i):ℕ):ℝ)≤Y) :
    columnSlack power Z i error col Y ≤ Y*((N*33)*((col.modulusEnd-col.early:ℕ):ℝ)+col.modulusEnd+E+3) := by
  have yp : 0≤Y := (Nat.cast_nonneg _).trans within
  refine (columnSlack_tight least ilo col density shape np norm err within).trans ?_
  gcongr; norm_num

#print axioms spatialSumSlack_bound
#print axioms columnSlack_bound
#print axioms spatialSumSlack_tight
#print axioms columnSlack_tight

end OppermannP2.BrunBudget
