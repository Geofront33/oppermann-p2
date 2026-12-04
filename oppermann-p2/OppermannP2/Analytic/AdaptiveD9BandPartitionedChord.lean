import OppermannP2.Analytic.AdaptiveD9BandAxes
import Mathlib.Tactic.Linarith

/-! A local marker chord and a longer refund chord can cover the same
height without additional refund evaluations at the marking boundaries. -/

namespace OppermannP2.AdaptiveD9BandAxes

def translate {small large : ℕ} (offset : ℕ) (fits : offset+small≤large) (k : Fin small) : Fin large :=
  ⟨offset+k.val, by have inside := k.isLt; omega⟩

theorem phase_translate {small large offset : ℕ} (fits : offset+small≤large) (even : offset%2=0)
    (k : Fin small) : phase (translate offset fits k) = phase k := by
  apply Fin.ext
  dsimp [phase,translate]
  omega

theorem ordinal_translate_val {small large offset : ℕ} (fits : offset+small≤large) (even : offset%2=0)
    (k : Fin small) : (ordinal (translate offset fits k)).val = offset/2+(ordinal k).val := by
  dsimp [ordinal,translate]
  omega

theorem chord_le_concave {span : ℕ} (enough : 4≤span) (model : Fin 2→ℝ→ℝ)
    (left right : Fin 2→ℝ)
    (concave : ∀ p, ConcaveOn ℝ (Set.Ici 0) (model p))
    (firstBound : ∀ p, left p≤model p 0)
    (lastBound : ∀ p, right p≤model p (2*(last enough p).val))
    (p : Fin 2) (j : Fin (axisLength span p)) : chord enough left right p j≤model p (2*j.val) := by
  have upper := convex_le_chord enough (fun p x => -model p x) (fun p => -left p) (fun p => -right p)
    (fun p => (concave p).neg) (fun p => neg_le_neg (firstBound p)) (fun p => neg_le_neg (lastBound p)) p j
  simpa only [chord,mul_neg,←neg_add,neg_le_neg_iff] using upper

theorem net_le_partitioned_chords {small large offset : ℕ}
    (piece : 4≤small) (whole : 4≤large) (fits : offset+small≤large) (k : Fin small)
    (mark rebate markSlack rebateSlack : ℝ) (markModel rebateModel : Fin 2→ℝ→ℝ)
    (markFirst markLast rebateFirst rebateLast : Fin 2→ℝ)
    (markConvex : ∀ p, ConvexOn ℝ (Set.Ici 0) (markModel p))
    (rebateConcave : ∀ p, ConcaveOn ℝ (Set.Ici 0) (rebateModel p))
    (markAtFirst : ∀ p, markModel p 0≤markFirst p)
    (markAtLast : ∀ p, markModel p (2*(last piece p).val)≤markLast p)
    (rebateAtFirst : ∀ p, rebateFirst p≤rebateModel p 0)
    (rebateAtLast : ∀ p, rebateLast p≤rebateModel p (2*(last whole p).val))
    (markBound : mark≤markModel (phase k) (2*(ordinal k).val)+markSlack)
    (rebateBound : rebateModel (phase (translate offset fits k)) (2*(ordinal (translate offset fits k)).val)≤
      rebate+rebateSlack) :
    mark-rebate≤bandChord piece markFirst markLast k-
      bandChord whole rebateFirst rebateLast (translate offset fits k)+markSlack+rebateSlack := by
  have upper := convex_le_chord piece markModel markFirst markLast markConvex markAtFirst markAtLast
    (phase k) (ordinal k)
  have lower := chord_le_concave whole rebateModel rebateFirst rebateLast rebateConcave rebateAtFirst rebateAtLast
    (phase (translate offset fits k)) (ordinal (translate offset fits k))
  unfold bandChord
  linarith only [upper,lower,markBound,rebateBound]

#print axioms phase_translate
#print axioms ordinal_translate_val
#print axioms chord_le_concave
#print axioms net_le_partitioned_chords

end OppermannP2.AdaptiveD9BandAxes
