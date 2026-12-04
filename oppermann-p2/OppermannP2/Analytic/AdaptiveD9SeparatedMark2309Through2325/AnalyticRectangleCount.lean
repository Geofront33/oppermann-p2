import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.Data

/-! The active marker columns use a prefix of the stored rectangle table. -/

namespace OppermannP2.AdaptiveD9SeparatedMark2309Through2325

open Finset
open WeightedFirstMarkedData (Column)

private def rectangleCount : Option Column → ℕ
  | none => 0
  | some col => col.modulusEnd - col.early

private theorem stored_rectangles : (markerData.toList.map rectangleCount).sum=17281 := by decide +kernel

private theorem count_eq (column : Option Column) :
    rectangleCount column = (column.map (fun c => c.modulusEnd - c.early)).getD 0 := by
  cases column <;> rfl

private theorem count_array (rows : Array (Option Column)) :
    (∑ i ∈ range rows.toList.length, rectangleCount (rows[i]?.join)) =
      (rows.toList.map rectangleCount).sum := by
  rw [Finset.sum_range]
  calc
    _ = ∑ i : Fin rows.toList.length, rectangleCount rows.toList[i.val] := by
      apply sum_congr rfl
      intro i _
      have fit : i.val < rows.size := by simp
      rw [Array.getElem?_eq_getElem fit, Option.join_some, Array.getElem_toList]
    _ = _ := Fin.sum_univ_fun_getElem _ _

theorem analytic_marker_rectangles :
    (∑ i ∈ Icc 59 262, ((columns i).map fun c => c.modulusEnd - c.early).getD 0) ≤ 17281 := by
  have fit : 204 ≤ markerData.toList.length := by decide +kernel
  calc
    _ = ∑ i ∈ range 204, rectangleCount (markerData[i]?.join) := by
      apply sum_bij (fun i _ => i - 59)
      · intro i member
        have range := mem_Icc.mp member
        exact mem_range.mpr (by omega)
      · intro i member j other same
        have ir := mem_Icc.mp member
        have jr := mem_Icc.mp other
        omega
      · intro i member
        have bound := mem_range.mp member
        exact ⟨59 + i, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i _
        rw [count_eq]
        rfl
    _ ≤ ∑ i ∈ range markerData.toList.length, rectangleCount (markerData[i]?.join) :=
      sum_le_sum_of_subset (range_subset_range.2 fit)
    _ = 17281 := (count_array markerData).trans stored_rectangles

#print axioms analytic_marker_rectangles

end OppermannP2.AdaptiveD9SeparatedMark2309Through2325
