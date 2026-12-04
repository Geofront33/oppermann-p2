import OppermannP2.Analytic.D9HeightEnvelope

/-! An endpoint comparison on a subinterval of a common spatial ledger. -/

namespace OppermannP2.D9Terminal

open HalfTable (scale)
open FineD9 (initialWord)
open BrunBudget (unit productWord)

/-- Transport an integer margin across a subinterval while keeping the
spatial anchor fixed to an earlier height. -/
theorem integer_margin_of_subinterval_endpoints
    {B Y anchor l u h harmonic late squares refund spatial pieces reserve : ℕ}
    (anchored : anchor ≤ l) (inside : l ≤ h) (below : h ≤ u)
    (live : 0 < Y) (fit : 4*(h+1) ≤ 3*Y)
    (base_normal : B ≤ scale) (spatial_normal : spatial ≤ unit)
    (left : (reserve:ℝ) < envelopeMargin B Y anchor harmonic late squares refund spatial pieces
      (l-anchor:ℕ))
    (right : (reserve:ℝ) < envelopeMargin B Y anchor harmonic late squares refund spatial pieces
      (u-anchor:ℕ)) :
    (reserve:ℤ) < ((B*initialWord (4*(h+1)) Y/scale:ℕ):ℤ) -
      ((harmonic+(productWord (heightWord (h-anchor)) spatial+pieces)+late:ℕ):ℤ) -
      squares+refund := by
  let d := h-anchor
  have bound : envelopeMargin B Y anchor harmonic late squares refund spatial pieces d ≥
      min (envelopeMargin B Y anchor harmonic late squares refund spatial pieces (l-anchor:ℕ))
          (envelopeMargin B Y anchor harmonic late squares refund spatial pieces (u-anchor:ℕ)) := by
    unfold envelopeMargin
    exact height_envelope_ge_min
      (by exact_mod_cast Nat.sub_le_sub_right inside anchor)
      (by exact_mod_cast Nat.sub_le_sub_right below anchor)
      (by norm_num [envelopeRatio]) (Nat.cast_nonneg spatial)
  have positive := (lt_min left right).trans_le bound
  have gross := initial_payout_lower live fit base_normal
  have space := spatial_payout_upper spatial_normal d
  have height_eq : (h:ℝ)=(anchor:ℝ)+d := by
    dsimp [d]
    rw [Nat.cast_sub (anchored.trans inside)]
    ring
  have payout_eq : (B:ℝ)*(3*Y-((4*(h+1):ℕ):ℝ))/Y =
      (B:ℝ)*(3*Y-4*((anchor:ℝ)+1))/Y-(4*(B:ℝ)/Y)*d := by
    push_cast
    rw [height_eq]
    ring
  rw [payout_eq] at gross
  unfold envelopeMargin at positive
  rw [Real.rpow_natCast] at positive
  have real : (reserve:ℝ) < ((B*initialWord (4*(h+1)) Y/scale:ℕ):ℝ) -
      ((harmonic+(productWord (heightWord d) spatial+pieces)+late:ℕ):ℝ) - squares+refund := by
    push_cast
    linarith only [positive,gross,space]
  apply (Int.cast_lt (R:=ℝ)).mp
  simpa only [Int.cast_sub,Int.cast_add,Int.cast_natCast] using real

#print axioms integer_margin_of_subinterval_endpoints

end OppermannP2.D9Terminal
