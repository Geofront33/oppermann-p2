import OppermannP2.Analytic.HeadTail.HeadTailLowPartitionAudit

/-! Collect uniform fixed-shift prices after partitioning a physical box. -/

namespace OppermannP2.HeadTailAveragePrice

open Finset ScoreSieveShiftedMass
open private mean_sum from OppermannP2.Analytic.HeadTail.PrefixAssemblyAudit

noncomputable section

theorem abs_mean_le {W : ℕ} {f : ℕ → ℝ} {price : ℝ} (W0 : 0 < W)
    (uniform : ∀ u < W, ∀ v < W, |f (u+v)| ≤ price) :
    |triangularMean W f| ≤ price := by
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [← mean_const W0 (-price)]
    exact mean_mono (fun u hu v hv => (abs_le.mp (uniform u hu v hv)).1)
  · rw [← mean_const W0 price]
    exact mean_mono (fun u hu v hv => (abs_le.mp (uniform u hu v hv)).2)

theorem abs_mean_eq_parts_le {α : Type*} (parts : Finset α) {W : ℕ}
    {f : ℕ → ℝ} {term : α → ℕ → ℝ} (reindex : ∀ s, f s = ∑ a ∈ parts, term a s) :
    |triangularMean W f| ≤ ∑ a ∈ parts, |triangularMean W (term a)| := by
  rw [funext reindex,mean_sum]
  exact abs_sum_le_sum_abs _ _

/-- Axis and fold partitions may be priced by separate lemmas. The final
sum interchanges box and part, so a part contributes only its own boxes. -/
theorem sum_mean_price {ι α : Type*} (boxes : Finset ι) (parts : Finset α) {W : ℕ}
    (W0 : 0 < W) (f : ι → ℕ → ℝ) (term : α → ι → ℕ → ℝ)
    (price : α → ι → ℝ) (budget : α → ℝ)
    (reindex : ∀ k ∈ boxes, ∀ s, f k s = ∑ a ∈ parts, term a k s)
    (uniform : ∀ a ∈ parts, ∀ k ∈ boxes, ∀ s, |term a k s| ≤ price a k)
    (payment : ∀ a ∈ parts, (∑ k ∈ boxes, price a k) ≤ budget a) :
    (∑ k ∈ boxes, |triangularMean W (f k)|) ≤ ∑ a ∈ parts, budget a := by
  calc
    _ ≤ ∑ k ∈ boxes, ∑ a ∈ parts, |triangularMean W (term a k)| :=
      sum_le_sum (fun k hk => abs_mean_eq_parts_le parts (reindex k hk))
    _ ≤ ∑ k ∈ boxes, ∑ a ∈ parts, price a k := by
      exact sum_le_sum (fun k hk => sum_le_sum fun a ha => abs_mean_le W0 (fun u _ v _ => uniform a ha k hk (u+v)))
    _ = ∑ a ∈ parts, ∑ k ∈ boxes, price a k := sum_comm
    _ ≤ _ := sum_le_sum payment

#print axioms sum_mean_price

end
end OppermannP2.HeadTailAveragePrice
