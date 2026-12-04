import OppermannP2.Analytic.ButhePsiGapReplay
import OppermannP2.Analytic.ButheWideLogWords

/-! Actual prime-power transitions with the wide logarithm words. -/

namespace OppermannP2.ButheTransfer

open Chebyshev Real OppermannP2.ExplicitChebyshevButhe

/-- Update both endpoints of the existing carry state with one shared bin search. -/
def widePsiNext (s : GapPsiState) (p : ℕ) : GapPsiState :=
  let increment := wideLogWords p.minFac
  ⟨p, s.low + increment.1, s.high + increment.2⟩

/-- Across a certified prime-power jump, the wide words give exact new ψ bounds.
The interval of possible values widens by at most 4,600,000 carry units. -/
theorem widePsiNext_sound {s : GapPsiState} {p : ℕ} (hp : IsPrimePow p) (below : s.site < p)
    (he : p.log2 ≤ 36) (gap : ∀ t, s.site < t → t < p → ¬ IsPrimePow t)
    (carry : GapPsiBounds s) :
    GapPsiBounds (widePsiNext s p) ∧
      (widePsiNext s p).high + s.low ≤ (widePsiNext s p).low + s.high + 4600000 := by
  have exponent : p.minFac.log2 ≤ 36 := by
    apply le_trans _ he
    simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) (Nat.minFac_le hp.pos)
  have checked := wideLogWords_sound (Nat.minFac_pos p) exponent
  have addLog := psi_primePower_step below hp gap
  rcases carry with ⟨low, high⟩
  constructor
  · change ((s.low + (wideLogWords p.minFac).1 : ℕ) : ℝ) / logDen ≤ psi p ∧
      psi p ≤ ((s.high + (wideLogWords p.minFac).2 : ℕ) : ℝ) / logDen
    rw [addLog, Nat.cast_add, Nat.cast_add, add_div, add_div]
    exact ⟨add_le_add low checked.1, add_le_add high checked.2.1⟩
  · have w := checked.2.2
    change s.high + (wideLogWords p.minFac).2 + s.low ≤
      s.low + (wideLogWords p.minFac).1 + s.high + 4600000
    omega

/-- Feed a checked bitmap directly into a wide logarithm update. -/
theorem widePsiNext_of_mask {origin width mask p : ℕ} {s : GapPsiState}
    (cert : CorrectPowerMask origin width mask) (start : origin ≤ s.site)
    (before : s.site < p) (final : p ≤ origin + width) (he : p.log2 ≤ 36)
    (hit : mask.testBit (p - origin) = true) (gap : EmptyPowerGap origin mask s.site p)
    (carry : GapPsiBounds s) :
    GapPsiBounds (widePsiNext s p) ∧
      (widePsiNext s p).high + s.low ≤ (widePsiNext s p).low + s.high + 4600000 := by
  have op : origin ≤ p := start.trans before.le
  have marked := (cert (p - origin) (by omega)).mp hit
  rw [Nat.add_sub_of_le op] at marked
  exact widePsiNext_sound marked before he (emptyPowerGap_sound cert start final gap) carry

end OppermannP2.ButheTransfer
