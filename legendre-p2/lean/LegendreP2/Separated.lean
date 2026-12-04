module

public import LegendreP2.Comparison

@[expose] public section

namespace LegendreP2.Comparison

noncomputable section
open scoped BigOperators

/-- An individual (external coefficient, bounded left weight, bounded right
weight) appearing in the expansion of a comparison mask. -/
structure Term (α β : Type*) where
  scale : ℂ
  left : α → ℂ
  right : β → ℂ
  leftBound : ∀ i, ‖left i‖ ≤ 1
  rightBound : ∀ j, ‖right j‖ ≤ 1

def Term.point (t : Term α β) (i : α) (j : β) : ℂ := t.scale*(t.left i*t.right j)

def Term.rescale (r : ℝ) (t : Term α β) : Term α β := { t with scale := r*t.scale }

def Term.times (x y : Term α β) : Term α β where
  scale := x.scale*y.scale
  left i := x.left i*y.left i
  right j := x.right j*y.right j
  leftBound i := (norm_mul ..).le.trans (mul_le_one₀ (x.leftBound i) (norm_nonneg _) (y.leftBound i))
  rightBound j := (norm_mul ..).le.trans (mul_le_one₀ (x.rightBound j) (norm_nonneg _) (y.rightBound j))

def Formula.terms : Formula α β → List (Term α β)
  | .atom a b ha hb => [⟨1,a,b,ha,hb⟩]
  | .scale r f => f.terms.map (Term.rescale r)
  | .add f g => f.terms++g.terms
  | .mul f g => f.terms.flatMap (fun x => g.terms.map (Term.times x))

private theorem sum_map_left {R : Type*} [Semiring R] (a : R) (xs : List γ) (w : γ → R) :
    (xs.map (fun x => a*w x)).sum=a*(xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]

private theorem sum_pairs {R : Type*} [CommSemiring R] (xs ys : List γ) (w : γ → R)
    (f : γ → γ → γ) (hm : ∀ x y, w (f x y)=w x*w y) :
    ((xs.flatMap (fun x => ys.map (f x))).map w).sum=(xs.map w).sum*(ys.map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih,add_mul]
    congr 1
    simpa only [List.map_map,Function.comp_def,hm] using sum_map_left (w x) ys w

/-- The expansion reconstructs every entry of the matrix pointwise. -/
theorem Formula.terms_value (f : Formula α β) (i : α) (j : β) :
    (f.terms.map (fun t => t.point i j)).sum=f.value i j := by
  induction f with
  | atom a b ha hb => simp [terms,Term.point,value]
  | scale r f ih =>
    have he (t : Term _ _) : (Term.rescale r t).point i j=(r:ℂ)*t.point i j := by
      simp [Term.rescale,Term.point,mul_assoc]
    simp only [terms,value,List.map_map,Function.comp_def,he,sum_map_left,ih]
  | add f g hf hg => simp [terms,value,hf,hg]
  | mul f g hf hg =>
    have he (x y : Term _ _) : (x.times y).point i j=x.point i j*y.point i j := by
      unfold Term.times Term.point; ring
    simpa only [terms,value,hf,hg] using sum_pairs f.terms g.terms (fun t => t.point i j) Term.times he

/-- The sum of absolute external coefficients is precisely the computed
budget, with signs, repeats, and all products included. -/
theorem Formula.terms_cost (f : Formula α β) : (f.terms.map (fun t => ‖t.scale‖)).sum=f.cost := by
  induction f with
  | atom a b ha hb => simp [terms,cost]
  | scale r f ih =>
    have he (t : Term α β) : ‖(Term.rescale r t).scale‖=|r| * ‖t.scale‖ := by
      simp [Term.rescale]
    simp only [terms,cost,List.map_map,Function.comp_def,he,sum_map_left,ih]
  | add f g hf hg => simp [terms,cost,hf,hg]
  | mul f g hf hg =>
    have he (x y : Term α β) : ‖(x.times y).scale‖=‖x.scale‖*‖y.scale‖ := norm_mul ..
    simpa only [terms,cost,hf,hg] using sum_pairs f.terms g.terms (fun t => ‖t.scale‖) Term.times he

/-- Simultaneous order comparisons yield an explicit list of separated
weights, independent of the test kernel. -/
theorem cuts_expansion (A : Finset α) (cs : List (Cut α β)) :
    ∃ ts : List (Term α β),
      (ts.map (fun t => ‖t.scale‖)).sum=(1+((A.card.log2+1:ℕ):ℝ)/2)^cs.length ∧
      ∀ i ∈ A, ∀ j, (ts.map (fun t => t.point i j)).sum = masks cs i j := by
  suffices H : ∃ f : Formula α β, f.cost=(1+((A.card.log2+1:ℕ):ℝ)/2)^cs.length ∧
      ∀ i ∈ A, ∀ j, f.value i j = masks cs i j by
    obtain ⟨f,hc,hv⟩ := H
    exact ⟨f.terms,f.terms_cost.trans hc,fun i hi j => (f.terms_value i j).trans (hv i hi j)⟩
  induction cs with
  | nil =>
    refine ⟨.atom (fun _ => 1) (fun _ => 1) (by simp) (by simp),?_,?_⟩
    · simp [Formula.cost]
    · simp [Formula.value,masks]
  | cons c cs ih =>
    obtain ⟨f,fc,fv⟩ := c.separate A
    obtain ⟨g,gc,gv⟩ := ih
    refine ⟨.mul f g,?_,?_⟩
    · simp [Formula.cost,fc,gc,pow_succ,mul_comm]
    · intro i hi j
      rw [Formula.value,fv i hi j,gv i hi j]
      rfl

end
end LegendreP2.Comparison
