module

public import LegendreP2.RectangleFamily
public import LegendreP2.Separated

@[expose] public section

namespace LegendreP2.RectangleFamily

open Bilinear Comparison
open scoped BigOperators
noncomputable section

private def absorb (b : Box) (t : Term ℕ ℕ) : Box :=
  { b with scale := b.scale*t.scale, a := fun m => b.a m*t.left m, b := fun l => b.b l*t.right l }

private theorem admissible_absorb {X : ℝ} {b : Box} (h : Admissible X b) (t : Term ℕ ℕ) :
    Admissible X (absorb b t) where
  hM := h.hM
  hN := h.hN
  he := h.he
  coeffM i hi := (norm_mul ..).le.trans (mul_le_one₀ (h.coeffM i hi) (norm_nonneg _) (t.leftBound i))
  coeffN j hj := (norm_mul ..).le.trans (mul_le_one₀ (h.coeffN j hj) (norm_nonneg _) (t.rightBound j))
  esize := h.esize
  balance := h.balance
  size := h.size
  shorter := h.shorter

private theorem list_finset (ts : List α) (s : Finset β) (w : α → β → ℂ) :
    (ts.map (fun t => ∑ i ∈ s, w t i)).sum = ∑ i ∈ s, (ts.map (fun t => w t i)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]

private theorem scale_list {R : Type*} [Semiring R] (a : R) (ts : List α) (w : α → R) :
    (ts.map (fun t => a*w t)).sum = a*(ts.map w).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons,List.sum_cons,mul_add,ih]

private theorem absorb_term (b : Box) (t : Term ℕ ℕ) (u v : ℝ) :
    term u v (absorb b t) = b.scale * ∑ m ∈ Finset.Ico b.M (2*b.M), ∑ l ∈ Finset.Ico b.N (2*b.N),
      (b.a m*b.b l*(remainder u v (b.e*m*l):ℂ))*t.point m l := by
  simp only [term,absorb,Finset.mul_sum,Term.point]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Actual separated boxes in the input format of the numerical family
estimate. Their external coefficients have the claimed log budget and their
sum is exactly the original masked rectangle at every pair of endpoints. -/
theorem separated_boxes {X : ℝ} (hX : 1 ≤ X) (hlog : 8900 ≤ Real.log X) (b : Box)
    (adm : Admissible X b) (hshort : (b.M:ℝ) ≤ X^(2*(0.55-14/29)+0.124:ℝ))
    (cs : List (Cut ℕ ℕ)) (hc : cs.length ≤ 5) :
    ∃ boxes : List Box, (∀ a ∈ boxes, Admissible X a) ∧
      (boxes.map (fun a => ‖a.scale‖)).sum ≤ ‖b.scale‖*(0.27*Real.log X)^5 ∧
      ∀ u v : ℝ, (boxes.map (term u v)).sum =
        b.scale * ∑ m ∈ Finset.Ico b.M (2*b.M), ∑ l ∈ Finset.Ico b.N (2*b.N),
          b.a m*b.b l*(remainder u v (b.e*m*l):ℂ)*masks cs m l := by
  let A := Finset.Ico b.M (2*b.M)
  let C : ℝ := 1+((b.M.log2+1:ℕ):ℝ)/2
  obtain ⟨ts,sc,hv⟩ := cuts_expansion (β:=ℕ) A cs
  have hsc : (ts.map (fun t => ‖t.scale‖)).sum = C^cs.length := by
    simpa [A,C,two_mul] using sc
  refine ⟨ts.map (absorb b),?_,?_,?_⟩
  · intro t ht
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ht
    exact admissible_absorb adm v
  · have hC := cut_cost b.M hX hlog hshort
    have c0 : 0 ≤ C := by dsimp [C]; positivity
    have c1 : 1 ≤ 0.27*Real.log X := by linarith
    simp only [List.map_map,Function.comp_def,absorb,norm_mul,scale_list,hsc]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ c0 hC _).trans (pow_le_pow_right₀ c1 hc)) (norm_nonneg _)
  · intro u v
    simp only [List.map_map,Function.comp_def,absorb_term,scale_list, list_finset]
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    apply Finset.sum_congr rfl
    intro l _
    rw [hv m hm l]

end
end LegendreP2.RectangleFamily
