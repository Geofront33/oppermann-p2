import OppermannP2.Analytic.ButheWidePsiStep
import OppermannP2.Analytic.ButhePsiSegmentSieve

/-! Segmented ψ replay with wide logarithm words and two choices of endpoint checks. -/

namespace OppermannP2.ButheTransfer

open Chebyshev Real LegendreP2.CompletePrimes
open OppermannP2.ExplicitChebyshevButhe
open private SignedBudget signedBudget_sound endpoint_state from
  OppermannP2.Analytic.ButhePsiGapReplay
open private difference_le_nat_sub from OppermannP2.Analytic.ExplicitChebyshevSmall

private abbrev WidePsiStep (signs : Bool) (origin width mask : ℕ) (s : GapPsiState) (p : ℕ) : Prop :=
  origin ≤ s.site ∧ s.site < p ∧ p ≤ origin + width ∧ p.log2 ≤ 36 ∧
    mask.testBit (p - origin) = true ∧
    ((mask >>> (s.site + 1 - origin)) % 2 ^ (p - (s.site + 1)) = 0) ∧
    (signs = true → 100 < p → SignedBudget s.site (s.high - logDen * s.site) ∧
      SignedBudget p (logDen * p - s.low))

/-- Check every prime-power jump in a segment, using the certified integer
bin search. Sign checks can be performed at each jump or by one bucket budget. -/
def replayWidePsiGaps (signs : Bool) (origin width mask : ℕ) :
    List ℕ → GapPsiState → Option GapPsiState
  | [], s => some s
  | p :: sites, s =>
    if WidePsiStep signs origin width mask s p then
      replayWidePsiGaps signs origin width mask sites (widePsiNext s p)
    else none

/-- The accepted terminal carry bounds ψ. With sign checks enabled, every real
point before it is certified. The carry width growth is bounded in both modes. -/
theorem replayWidePsiGaps_sound {signs : Bool} {origin width mask : ℕ} {sites : List ℕ}
    {s fin : GapPsiState} (cert : CorrectPowerMask origin width mask) (pos : 1 ≤ s.site)
    (carry : GapPsiBounds s) (ok : replayWidePsiGaps signs origin width mask sites s = some fin) :
    GapPsiBounds fin ∧ s.site ≤ fin.site ∧
    fin.high + s.low ≤ fin.low + s.high + 4600000 * sites.length ∧
    (signs = true → ∀ x : ℝ, (s.site : ℝ) ≤ x → 100 ≤ x → x < fin.site →
      |x - psi x| ≤ 0.81 * sqrt x) := by
  induction sites generalizing s with
  | nil =>
    simp only [replayWidePsiGaps, Option.some.injEq] at ok
    subst fin
    exact ⟨carry, le_rfl, by simp [Nat.add_comm],
      fun _ _ lo _ hi => False.elim (hi.not_ge lo)⟩
  | cons p sites ih =>
    simp only [replayWidePsiGaps] at ok
    split at ok
    · rename_i step
      obtain ⟨start, before, edge, exponent, hit, gap, budget⟩ := step
      have first := widePsiNext_of_mask cert start before edge exponent hit gap carry
      have next : (widePsiNext s p).site = p := rfl
      have nextPos : 1 ≤ (widePsiNext s p).site := next ▸ pos.trans before.le
      have rest := ih nextPos first.1 ok
      refine ⟨rest.1, before.le.trans (next ▸ rest.2.1), ?_, ?_⟩
      · have gain := first.2
        have cost := rest.2.2.1
        simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
        omega
      · intro signsOn x lo hx hi
        rcases lt_or_ge x (p : ℝ) with left | right
        · have p100 : 100 < p := by exact_mod_cast hx.trans_lt left
          have endpoints := endpoint_state carry (budget signsOn p100)
          exact psi_bound_of_endpoints pos (by norm_num) (by norm_num) lo left
            (emptyPowerGap_sound cert start edge gap) endpoints.1 endpoints.2
        · exact rest.2.2.2 signsOn x (next.symm ▸ right) hx hi
    · contradiction

/-- Add a wide-word replay with per-gap sign checks to an existing prefix. -/
theorem extendVerifiedWidePsi {origin width mask : ℕ} {sites : List ℕ} {s fin : GapPsiState}
    (cert : CorrectPowerMask origin width mask) (pos : 1 ≤ s.site) (old : VerifiedGapPsi s)
    (ok : replayWidePsiGaps true origin width mask sites s = some fin) : VerifiedGapPsi fin := by
  have check := replayWidePsiGaps_sound cert pos old.1 ok
  refine ⟨check.1, ?_⟩
  intro x hx top
  rcases lt_or_ge x (s.site : ℝ) with left | right
  · exact old.2 x hx left
  · exact check.2.2.2 rfl x right hx top

/-- Execute a segment using only the checked prime prefix needed for the entire
first Büthe band. The candidate mask can be computed outside the kernel, then
its exact equality with the sieve is checked. -/
theorem extendVerifiedWidePsi_earlyBand {origin width basis mask : ℕ} {sites : List ℕ}
    {s fin : GapPsiState} (begin : 2 ≤ origin) (sep : (origin + width).sqrt < origin)
    (top : origin + width ≤ 5 * 10^10) (basisChecked : bits % 2 ^ 223607 = basis)
    (maskChecked : powerMask origin width (segmentPrimeMask origin width basis) basis = mask)
    (pos : 1 ≤ s.site) (old : VerifiedGapPsi s)
    (ok : replayWidePsiGaps true origin width mask sites s = some fin) : VerifiedGapPsi fin := by
  apply extendVerifiedWidePsi _ pos old ok
  rw [← maskChecked]
  exact segmentPowerMask_earlyBand begin sep top basisChecked

/-- A single block can use mixed endpoints when its two signed margins allow it. -/
theorem psi_bound_of_bucket_envelope {a b x c : ℝ} (ha : 1 ≤ a) (c0 : 0 ≤ c) (c2 : c ≤ 2)
    (ax : a ≤ x) (xb : x ≤ b) (left : psi b - a ≤ c * sqrt a)
    (right : b - psi a ≤ c * sqrt b) : |x - psi x| ≤ c * sqrt x := by
  have lo := psi_mono ax
  have hi := psi_mono xb
  have root := mul_le_mul_of_nonneg_left (sqrt_le_sqrt ax) c0
  have inc := sub_sqrt_mono c2 (ha.trans ax) xb
  rw [abs_le]
  exact ⟨by linarith only [hi, left, ax, root], by linarith only [lo, inc, right]⟩

/-- The fixed-point form of the two mixed endpoint tests of a bucket. -/
abbrev WidePsiBucketBudget (s fin : GapPsiState) : Prop :=
  SignedBudget s.site (fin.high - logDen * s.site) ∧
    SignedBudget fin.site (logDen * fin.site - s.low)

/-- A checked carry and two mixed endpoint tests suffice for the whole bucket. -/
theorem extendVerifiedWidePsi_bucket_of_bounds {s fin : GapPsiState}
    (pos : 1 ≤ s.site) (old : VerifiedGapPsi s) (carry : GapPsiBounds fin)
    (budget : WidePsiBucketBudget s fin) : VerifiedGapPsi fin := by
  have d : 0 < (logDen : ℝ) := by norm_num [logDen, gridPrecision]
  have high : psi fin.site - (s.site : ℝ) ≤ 0.81 * sqrt s.site := by
    calc
      _ ≤ (fin.high : ℝ) / logDen - s.site := sub_le_sub_right carry.2 _
      _ = ((fin.high : ℝ) - ((logDen * s.site : ℕ) : ℝ)) / logDen := by
        push_cast
        field_simp
      _ ≤ ((fin.high - logDen * s.site : ℕ) : ℝ) / logDen :=
        div_le_div_of_nonneg_right (difference_le_nat_sub _ _) d.le
      _ ≤ _ := signedBudget_sound budget.1
  have low : (fin.site : ℝ) - psi s.site ≤ 0.81 * sqrt fin.site := by
    calc
      _ ≤ (fin.site : ℝ) - (s.low : ℝ) / logDen := sub_le_sub_left old.1.1 _
      _ = (((logDen * fin.site : ℕ) : ℝ) - (s.low : ℝ)) / logDen := by
        push_cast
        field_simp
      _ ≤ ((logDen * fin.site - s.low : ℕ) : ℝ) / logDen :=
        div_le_div_of_nonneg_right (difference_le_nat_sub _ _) d.le
      _ ≤ _ := signedBudget_sound budget.2
  refine ⟨carry, ?_⟩
  intro x hx top
  rcases lt_or_ge x (s.site : ℝ) with left | right
  · exact old.2 x hx left
  · exact psi_bound_of_bucket_envelope (by exact_mod_cast pos) (by norm_num) (by norm_num)
      right top.le high low

/-- Use a mixed endpoint budget after replaying only jump locations and carry bounds. -/
theorem extendVerifiedWidePsi_bucket {origin width mask : ℕ} {sites : List ℕ}
    {s fin : GapPsiState} (cert : CorrectPowerMask origin width mask) (pos : 1 ≤ s.site)
    (old : VerifiedGapPsi s) (ok : replayWidePsiGaps false origin width mask sites s = some fin)
    (budget : WidePsiBucketBudget s fin) : VerifiedGapPsi fin :=
  extendVerifiedWidePsi_bucket_of_bounds pos old (replayWidePsiGaps_sound cert pos old.1 ok).1 budget

end OppermannP2.ButheTransfer
