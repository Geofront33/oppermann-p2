module

public import LegendreP2.NestedGeometry

@[expose] public section

namespace LegendreP2.NestedGeometry

noncomputable section
open scoped Classical

/-- First checked-layer parity after consuming a block of factors. -/
def after (checked : Bool) : List ℕ → Bool
  | [] => checked
  | _::qs => after (!checked) qs

/-- Largest checked prefix times the cube of its terminal prime;
zero for a block without a checked prime. -/
def height (P : ℕ) (checked : Bool) : List ℕ → ℕ
  | [] => 0
  | q::qs => max (if checked then P*q^3 else 0) (height (P*q) (!checked) qs)

theorem supported_iff_height {D : ℝ} (hD : 0<D) (P : ℕ) (b : Bool) (xs : List ℕ) :
    supported D P b xs ↔ (height P b xs:ℝ)<D := by
  induction xs generalizing P b with
  | nil => simp [supported,height,hD]
  | cons q qs ih =>
    cases b <;> simp [supported,height,ih,Nat.cast_max]

theorem height_scale (P Q : ℕ) (b : Bool) (xs : List ℕ) :
    height (P*Q) b xs=P*height Q b xs := by
  induction xs generalizing Q b with
  | nil => simp [height]
  | cons q qs ih =>
    cases b <;> simp [height,mul_assoc,ih,Nat.mul_max_mul_left]

theorem height_append (P : ℕ) (b : Bool) (s t : List ℕ) :
    height P b (s++t)=max (height P b s) (height (P*s.prod) (after b s) t) := by
  induction s generalizing P b with
  | nil => simp [height,after]
  | cons q qs ih =>
    simp only [height,after,List.prod_cons,List.cons_append,ih,max_assoc,mul_assoc]

theorem after_append (b : Bool) (s t : List ℕ) : after b (s++t)=after (after b s) t := by
  induction s generalizing b with
  | nil => rfl
  | cons q qs ih => exact ih _

/-- Exact three-block criterion for an ordered prefix s, middle c, suffix h,
regardless of empty blocks or their starting parities. -/
theorem three_layers {D : ℝ} (hD : 0 < D) (b : Bool) (s c h : List ℕ) :
    supported D 1 b (s++c++h) ↔
      (height 1 b s:ℝ)<D ∧
      (s.prod:ℝ)*height 1 (after b s) c < D ∧
      ((s.prod:ℝ)*height 1 (after (after b s) c) h)*c.prod < D := by
  rw [supported_iff_height hD,height_append,height_append,after_append]
  simp only [List.prod_append,one_mul,Nat.cast_max,max_lt_iff]
  have hc := height_scale s.prod 1 (after b s) c
  have hh := height_scale (s.prod*c.prod) 1 (after (after b s) c) h
  simp only [mul_one] at hc hh
  rw [hc,hh]
  push_cast
  rw [and_assoc]
  ring_nf

def linearCut (f : α → ℝ) (k d : β → ℝ) (hk : ∀ j, 0 ≤ k j) : Comparison.Cut α β where
  key := f
  accepts t j := t*k j<d j
  down h ht := (mul_le_mul_of_nonneg_right h (hk _)).trans_lt ht

theorem linearCut_value (f : α → ℝ) (k d : β → ℝ) (hk : ∀ j, 0 ≤ k j) (i : α) (j : β) :
    (linearCut f k d hk).mask i j = if f i*k j<d j then 1 else 0 := by
  classical
  unfold Comparison.Cut.mask linearCut
  split_ifs <;> rfl

/-- All three actual Rosser tests are cross-axis comparisons. Positioning the
start flags separately permits each test to be expressed in one comparison. -/
def rosserCuts (s h : α → List ℕ) (c : β → List ℕ) (D : β → ℝ) (b bC bH : Bool) :
    List (Comparison.Cut α β) := [
  linearCut (fun i => height 1 b (s i)) (fun _ => 1) D (fun _ => zero_le_one),
  linearCut (fun i => (s i).prod) (fun j => height 1 bC (c j)) D (fun _ => Nat.cast_nonneg _),
  linearCut (fun i => ((s i).prod:ℝ)*height 1 bH (h i)) (fun j => (c j).prod) D
    (fun _ => Nat.cast_nonneg _)]

theorem rosserCuts_exact (s h : α → List ℕ) (c : β → List ℕ) (D : β → ℝ) (b bC bH : Bool)
    (i : α) (j : β) (hD : 0<D j) (hC : after b (s i)=bC) (hH : after bC (c j)=bH) :
    Comparison.masks (rosserCuts s h c D b bC bH) i j =
      (if supported (D j) 1 b (s i++c j++h i) then 1 else 0 : ℂ) := by
  classical
  simp only [Comparison.masks,rosserCuts,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    linearCut_value,mul_one,three_layers hD,hC,hH]
  split_ifs <;> simp_all <;> grind

/-- For a two-sided threshold the difference of these two single comparisons
suffices. The lower endpoint belongs to the admissible interval. -/
theorem two_sided {a lo hi : ℝ} (h : lo ≤ hi) :
    (if lo ≤ a ∧ a < hi then (1:ℂ) else 0) =
      (if a<hi then 1 else 0) - (if a<lo then 1 else 0) := by
  split_ifs <;> simp_all <;> linarith

/-- The nonempty-middle mixed branch uses these two five-comparison terms.
Its first test reads "largest middle factor below the row cutoff", the
second tests the strict boundary between the middle and suffix. -/
def fiveCuts (s h : α → List ℕ) (c : β → List ℕ) (D : β → ℝ) (b bC bH : Bool)
    (rowCut suffixMax : α → ℝ) (middleMax middleMin : β → ℝ) : List (Comparison.Cut α β) :=
  linearCut (fun i => -rowCut i) (fun _ => 1) (fun j => -middleMax j) (fun _ => zero_le_one) ::
  linearCut suffixMax (fun _ => 1) middleMin (fun _ => zero_le_one) ::
  rosserCuts s h c D b bC bH

theorem fiveCuts_length (s h : α → List ℕ) (c : β → List ℕ) (D : β → ℝ) (b bC bH : Bool)
    (rowCut suffixMax : α → ℝ) (middleMax middleMin : β → ℝ) :
    (fiveCuts s h c D b bC bH rowCut suffixMax middleMax middleMin).length=5 := rfl

theorem masks_cons (t : Comparison.Cut α β) (cs : List (Comparison.Cut α β)) (i : α) (j : β) :
    Comparison.masks (t::cs) i j = t.mask i j * Comparison.masks cs i j := rfl

theorem fiveCuts_exact (s h : α → List ℕ) (c : β → List ℕ) (D : β → ℝ) (b bC bH : Bool)
    (lo hi suffixMax : α → ℝ) (middleMax middleMin : β → ℝ)
    (i : α) (j : β) (hD : 0 < D j) (hC : after b (s i)=bC) (hH : after bC (c j)=bH)
    (hw : lo i ≤ hi i) :
    Comparison.masks (fiveCuts s h c D b bC bH hi suffixMax middleMax middleMin) i j -
      Comparison.masks (fiveCuts s h c D b bC bH lo suffixMax middleMax middleMin) i j =
      (if lo i ≤ middleMax j ∧ middleMax j < hi i ∧ suffixMax i < middleMin j ∧
          supported (D j) 1 b (s i++c j++h i) then 1 else 0 : ℂ) := by
  simp only [fiveCuts,masks_cons,linearCut_value,mul_one,neg_lt_neg_iff,
    rosserCuts_exact s h c D b bC bH i j hD hC hH, ← sub_mul, ← two_sided hw]
  split_ifs <;> simp_all

end
end LegendreP2.NestedGeometry
