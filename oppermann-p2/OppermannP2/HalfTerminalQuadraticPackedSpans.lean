import LegendreP2.SimdCachedOps

/-! Select and check a word on a union of address intervals. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedSpans

open LegendreP2.FiniteSieve SimdWords
open LegendreP2.Joint.Packed (bias biasWord view minimum_get)

set_option Elab.async false
set_option maxRecDepth 55000
set_option exponentiation.threshold 60000

abbrev Span := ℕ × ℕ

def Inside (s : ℕ) (spans : List Span) : Prop :=
  ∃ range ∈ spans, range.1≤s ∧ s<range.2

def select (positive negative : ℕ) : List Span → ℕ
  | [] => negative
  | range::rest =>
    let tail := select positive negative rest
    Simd.Cache.blend range.1 tail (Simd.Cache.blend range.2 positive tail)

theorem select_inside {positive negative s : ℕ} {spans : List Span} (inside : Inside s spans) :
    view (select positive negative spans) s=view positive s := by
  induction spans with
  | nil => simp [Inside] at inside
  | cons range rest ih =>
    obtain ⟨found,used,left,right⟩ := inside
    have use : found=range ∨ found∈rest := List.mem_cons.mp used
    simp only [select,view,Simd.Cache.blend_eq,mix_get]
    by_cases start : s<range.1
    · rw [ite_eq_left start]
      exact ih ⟨found,use.resolve_left (by intro eq; rw [eq] at left; omega),left,right⟩
    · rw [ite_eq_right start]
      by_cases stop : s<range.2
      · rw [ite_eq_left stop]
      · rw [ite_eq_right stop]
        exact ih ⟨found,use.resolve_left (by intro eq; rw [eq] at right; omega),left,right⟩

theorem select_outside {positive negative s : ℕ} {spans : List Span} (outside : ¬ Inside s spans) :
    view (select positive negative spans) s=view negative s := by
  induction spans with
  | nil => rfl
  | cons range rest ih =>
    have later : ¬ Inside s rest := by
      rintro ⟨found,used,left,right⟩
      exact outside ⟨found,List.mem_cons_of_mem _ used,left,right⟩
    simp only [select,view,Simd.Cache.blend_eq,mix_get]
    by_cases start : s<range.1
    · rw [ite_eq_left start]
      exact ih later
    · have stop : ¬ s<range.2 := fun before =>
        outside ⟨range,List.mem_cons_self,le_of_not_gt start,before⟩
      rw [ite_eq_right start,ite_eq_right stop]
      exact ih later

private def lowerWord (n : ℕ) : ℕ := splat n (bias-2^63)
private def upperWord (n : ℕ) : ℕ := splat n (bias+2^63)

def checkMagnitude (n : ℕ) (masks : Simd.Cache.Masks) (spans : List Span) (word : ℕ) : Bool :=
  let chosen := select word (biasWord n) spans
  masks.minimum (lowerWord n) chosen == some (lowerWord n) &&
    masks.minimum (upperWord n) chosen == some chosen

theorem magnitude_at {n s word : ℕ} {spans : List Span} {masks : Simd.Cache.Masks}
    (canonical : masks=Simd.Cache.make n) (range : Inside s spans) (live : s < n)
    (checked : checkMagnitude n masks spans word = true) :
    -9223372036854775808 ≤ view word s ∧ view word s ≤ 9223372036854775808 := by
  subst masks
  obtain ⟨low,high⟩ := Bool.and_eq_true_iff.mp checked
  have lo := beq_iff_eq.mp low
  have hi := beq_iff_eq.mp high
  simp only [Simd.Cache.minimum_eq,min158_eq] at lo hi
  have lower := minimum_get lo live
  have upper := minimum_get hi live
  rw [select_inside range] at lower upper
  have minValue : view (lowerWord n) s = -9223372036854775808 := by
    rw [lowerWord,view,digit_splat _ _ _ (by decide),ite_eq_left live,bias]
    decide
  have maxValue : view (upperWord n) s = 9223372036854775808 := by
    rw [upperWord,view,digit_splat _ _ _ (by decide),ite_eq_left live,bias]
    decide
  rw [minValue] at lower
  rw [maxValue] at upper
  exact ⟨(le_of_eq lower).trans (min_le_right _ _),(le_of_eq upper).trans (min_le_left _ _)⟩

#print axioms select_inside
#print axioms magnitude_at

end OppermannP2.HalfTerminalQuadratic.PackedSpans
