import OppermannP2.Analytic.ScoreSieveIntervalFourier

/-! A finite collection of shifted comparisons and one interval on the
integer score lattice. Column cutoffs may lie outside the Fourier period. -/

namespace OppermannP2.ScoreSieveIntegerStrip

open Finset LegendreP2.Comparison LegendreP2.Comparison.Half
open ScoreSieveIntervalFourier ScoreSieveLevelAverage
open private bounded_ext from OppermannP2.Analytic.ScoreSieveWordMasksTransport
open scoped Classical

private def cutoff (D : ℕ) (x : ℤ) : ℕ := (max 0 (min ((D : ℤ)-1) x)).toNat

private theorem cutoff_lt {D : ℕ} (hD : 0 < D) (x : ℤ) : cutoff D x < D := by
  unfold cutoff
  have h₁ := min_le_left ((D : ℤ)-1) x
  have h₂ := max_le (show (0 : ℤ) ≤ (D : ℤ)-1 by omega) h₁
  have h₃ := le_max_left 0 (min ((D : ℤ)-1) x)
  omega

private theorem cutoff_compare {D : ℕ} {a : ℕ} (ha : a+1 < D) (x : ℤ) :
    a < cutoff D x ↔ (a : ℤ) < x := by
  unfold cutoff
  by_cases h₁ : x ≤ (D : ℤ)-1
  · rw [min_eq_right h₁]
    by_cases h₂ : 0 ≤ x
    · rw [max_eq_right h₂]
      omega
    · rw [max_eq_left (by omega)]
      omega
  · rw [min_eq_left (by omega), max_eq_right (by omega)]
    omega

private theorem cutoff_width {D w : ℕ} (l u : ℤ) (h : u-l ≤ w) :
    cutoff D u-cutoff D l ≤ w := by
  simp only [cutoff, max_def, min_def]
  split_ifs <;> omega

/-- Clipping the column endpoints preserves the strip and can only reduce
its width. All row addresses keep their original shift rates. -/
theorem transport_integer_strip {D ι : ℕ} [NeZero D] {α β : Type*} (W maxWidth : ℕ)
    (rate : Fin ι → ℕ) (rowScore : α → ℕ) (lowerEnd upperEnd : β → ℤ)
    (lhs : Fin ι → α → ℕ) (rhs : Fin ι → β → ℤ)
    (hrow : ∀ i, rowScore i + 2*(W-1) + 1 < D)
    (hlhs : ∀ k i, lhs k i + rate k*(2*(W-1)) + 1 < D)
    (hwidth : ∀ j, upperEnd j - lowerEnd j ≤ maxWidth)
    (weight : β → ℕ → ℂ) (envelope : ZMod (2*D) → ℝ)
    (hn : ∀ t, 0 ≤ envelope t) (hphase : ∀ j t, ‖rowPhase W (weight j) t‖ ≤ envelope t)
    {A : Finset α} {B : Finset β} {K : α → β → ℂ} {S : ℝ} (hK : Bounded A B K S) :
    Bounded A B (fun i j => ((W:ℂ)⁻¹^2 * ∑ u ∈ range W, ∑ v ∈ range W, weight j (u+v) *
      (if (lowerEnd j ≤ (rowScore i : ℤ)+(u+v) ∧ (rowScore i : ℤ)+(u+v) < upperEnd j) ∧
        (∀ k, (lhs k i : ℤ) + (rate k : ℤ)*(u+v) < rhs k j) then 1 else 0)) * K i j)
      ((letI : DecidableEq (Option (Fin ι)) := Classical.decEq _
        ∑ f : Option (Fin ι) → ZMod (2*D), (∏ l, ‖coeff D (f l)‖) * widthFactor D maxWidth (f none) *
          envelope (f none + ∑ k, f (some k) * rate k)) * S) := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  have h := transport_column_clipped_strip W maxWidth rate rowScore
    (fun j => cutoff D (lowerEnd j)) (fun j => cutoff D (upperEnd j))
    lhs (fun k j => cutoff D (rhs k j)) (fun i => by have := hrow i; omega)
    (fun j => cutoff_lt hD (upperEnd j)) (fun k i => by have := hlhs k i; omega)
    (fun k j => cutoff_lt hD (rhs k j)) (fun j => cutoff_width _ _ (hwidth j))
    weight envelope hn hphase hK
  apply bounded_ext h
  intro i j
  congr 2
  apply sum_congr rfl
  intro u hu
  apply sum_congr rfl
  intro v hv
  have hshift : u+v ≤ 2*(W-1) := by
    have hu' := mem_range.mp hu
    have hv' := mem_range.mp hv
    omega
  have hR : rowScore i+(u+v)+1 < D := by have := hrow i; omega
  have hL (k : Fin ι) : lhs k i + rate k*(u+v)+1 < D :=
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hshift) _) _).trans_lt (hlhs k i)
  have lower : cutoff D (lowerEnd j) ≤ rowScore i+(u+v) ↔
      lowerEnd j ≤ (rowScore i : ℤ)+(u+v) := by
    simpa only [not_lt, Nat.cast_add] using not_congr (cutoff_compare hR (lowerEnd j))
  simp only [lower, cutoff_compare hR, cutoff_compare (hL _), Nat.cast_add, Nat.cast_mul]

#print axioms transport_integer_strip

end OppermannP2.ScoreSieveIntegerStrip
