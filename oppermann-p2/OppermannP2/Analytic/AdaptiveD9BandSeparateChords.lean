import OppermannP2.Analytic.AdaptiveD9BandAxes
import Mathlib.Tactic.Linarith

/-! A marking chord can use a shorter interval than the concave refund chord. -/

namespace OppermannP2.AdaptiveD9BandAxes

theorem chord_le_concave {span : ℕ} (enough : 4 ≤ span) (model : Fin 2 → ℝ → ℝ)
    (left right : Fin 2 → ℝ) (concave : ∀ p, ConcaveOn ℝ (Set.Ici 0) (model p))
    (firstBound : ∀ p, left p ≤ model p 0)
    (lastBound : ∀ p, right p ≤ model p (2 * (last enough p).val))
    (p : Fin 2) (j : Fin (axisLength span p)) :
    chord enough left right p j ≤ model p (2 * j.val) := by
  have reflected := convex_le_chord enough (fun p h => -model p h) (fun p => -left p) (fun p => -right p)
    (fun p => (concave p).neg) (fun p => neg_le_neg (firstBound p)) (fun p => neg_le_neg (lastBound p)) p j
  have signs : chord enough (fun p => -left p) (fun p => -right p) p j = -chord enough left right p j := by
    unfold chord
    ring
  rw [signs] at reflected
  linarith only [reflected]

theorem signed_le_separate_chords {markSpan refundSpan : ℕ}
    (markEnough : 4 ≤ markSpan) (refundEnough : 4 ≤ refundSpan)
    (mark refund : Fin 2 → ℝ → ℝ) (markLeft markRight refundLeft refundRight : Fin 2 → ℝ)
    (markConvex : ∀ p, ConvexOn ℝ (Set.Ici 0) (mark p))
    (refundConcave : ∀ p, ConcaveOn ℝ (Set.Ici 0) (refund p))
    (markFirst : ∀ p, mark p 0 ≤ markLeft p)
    (markLast : ∀ p, mark p (2 * (last markEnough p).val) ≤ markRight p)
    (refundFirst : ∀ p, refundLeft p ≤ refund p 0)
    (refundLast : ∀ p, refundRight p ≤ refund p (2 * (last refundEnough p).val))
    (p : Fin 2) (markIndex : Fin (axisLength markSpan p)) (refundIndex : Fin (axisLength refundSpan p))
    (trim marked paid markSlack refundSlack : ℝ)
    (markBound : trim * marked ≤ mark p (2 * markIndex.val) + trim * markSlack)
    (refundBound : refund p (2 * refundIndex.val) ≤ trim * paid + trim * refundSlack) :
    trim * (marked - paid) ≤ chord markEnough markLeft markRight p markIndex -
      chord refundEnough refundLeft refundRight p refundIndex + trim * (markSlack + refundSlack) := by
  have upper := convex_le_chord markEnough mark markLeft markRight markConvex markFirst markLast p markIndex
  have lower := chord_le_concave refundEnough refund refundLeft refundRight refundConcave refundFirst refundLast p refundIndex
  linarith only [upper,lower,markBound,refundBound]

#print axioms chord_le_concave
#print axioms signed_le_separate_chords

end OppermannP2.AdaptiveD9BandAxes
