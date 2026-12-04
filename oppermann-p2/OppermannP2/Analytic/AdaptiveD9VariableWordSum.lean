import OppermannP2.Analytic.AdaptiveD9VariableReadouts

namespace OppermannP2.AdaptiveD9VariableReadouts

open Finset

theorem sum_boxDatum (rows : List ((ℕ×ℕ)×(ℕ×Bool))) (unique : (rows.map Prod.fst).Nodup) :
    (∑ b ∈ (rows.map Prod.fst).toFinset, (boxDatum rows b).1) = (rows.map (fun row => row.2.1)).sum := by
  induction rows with
  | nil => simp
  | cons r rest ih =>
    have concat := List.nodup_cons.mp unique
    have noHead : r.1 ∉ (rest.map Prod.fst).toFinset := fun h => concat.1 (List.mem_toFinset.mp h)
    have rPrice : (boxDatum (r::rest) r.1).1 = r.2.1 := by simp [boxDatum]
    have tails :
        (∑ b ∈ (rest.map Prod.fst).toFinset, (boxDatum (r::rest) b).1) =
        ∑ b ∈ (rest.map Prod.fst).toFinset, (boxDatum rest b).1 := by
      apply sum_congr rfl
      intro b hb
      have ne : r.1 ≠ b := fun h => noHead (h.symm ▸ hb)
      simp [boxDatum,ne]
    rw [List.map_cons,List.toFinset_cons,sum_insert noHead,rPrice,tails,ih concat.2,List.map_cons,List.sum_cons]

end OppermannP2.AdaptiveD9VariableReadouts
