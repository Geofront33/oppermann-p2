import OppermannP2.Analytic.ButhePsiDirect
import OppermannP2.Analytic.ButhePsiEndpoints

/-! A prime-power-gap replay for the finite square-root error of Chebyshev's ψ. -/

namespace OppermannP2.ButheTransfer

open Real Chebyshev ArithmeticFunction
open private den base psi_step GridCheck lowerIncr upperIncr log_bounds from
  OppermannP2.Analytic.ButhePsiDirect
open private difference_le_nat_sub from OppermannP2.Analytic.ExplicitChebyshevSmall

/-- A checked prime-power bitmap, with indices relative to the start of a block. -/
def CorrectPowerMask (origin width mask : ℕ) : Prop :=
  ∀ i ≤ width, mask.testBit i = true ↔ IsPrimePow (origin + i)

/-- The bitmap vanishes on the open gap `(m,p)`. -/
def EmptyPowerGap (origin mask m p : ℕ) : Prop :=
  (mask >>> (m + 1 - origin)) % 2 ^ (p - (m + 1)) = 0

/-- The integer bit operation certifies absence of prime powers on the whole gap. -/
theorem emptyPowerGap_sound {origin width mask m p : ℕ}
    (cert : CorrectPowerMask origin width mask) (initial : origin ≤ m)
    (final : p ≤ origin + width) (gap : EmptyPowerGap origin mask m p) :
    ∀ n, m < n → n < p → ¬ IsPrimePow n := by
  intro n lo hi h
  have os : origin ≤ n := by omega
  have hit : mask.testBit (n - origin) = true := by
    apply (cert _ (by omega)).mpr
    rwa [Nat.add_sub_of_le os]
  change (mask >>> (m + 1 - origin)) % 2 ^ (p - (m + 1)) = 0 at gap
  have ht := congrArg (fun z : ℕ => z.testBit (n - (m + 1))) gap
  have idx : n - (m + 1) < p - (m + 1) := by omega
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    show m + 1 - origin + (n - (m + 1)) = n - origin by omega, hit] at ht
  simp [idx] at ht

/-- Across consecutive prime powers there is just one von Mangoldt increment. -/
theorem psi_primePower_step {m p : ℕ} (mp : m < p) (hp : IsPrimePow p)
    (gap : ∀ n, m < n → n < p → ¬ IsPrimePow n) :
    psi p = psi m + Real.log p.minFac := by
  have pre : psi (((p - 1 : ℕ)) : ℝ) = psi m :=
    psi_eq_of_no_prime_power (by exact_mod_cast (show m ≤ p - 1 by omega))
      (by exact_mod_cast (show p - 1 < p by omega)) gap
  have next := psi_step (p - 1)
  rw [Nat.sub_add_cancel (show 1 ≤ p by omega), pre, base, ite_eq_left hp] at next
  exact next

/-- Prefix log bounds at a prime power or at the initial point `1`. -/
structure GapPsiState where
  site : ℕ
  low : ℕ
  high : ℕ
  deriving DecidableEq, Repr

/-- The next prime power and the fractional logarithmic bin of its prime base. -/
structure GapPsiRow where
  site : ℕ
  bin : ℕ
  deriving Repr

def GapPsiBounds (s : GapPsiState) : Prop :=
  (s.low : ℝ) / den ≤ psi s.site ∧ psi s.site ≤ (s.high : ℝ) / den

/-- A signed numerator is truncated at zero before squaring. -/
private abbrev SignedBudget (n w : ℕ) : Prop :=
  10000 * w ^ 2 ≤ 6561 * n * den ^ 2

open private budget_sound from OppermannP2.Analytic.ButhePsiDirect in
private theorem signedBudget_sound {n w : ℕ} (h : SignedBudget n w) :
    (w : ℝ) / den ≤ 0.81 * sqrt n := budget_sound h

private abbrev GapPsiStep (origin width mask : ℕ) (s : GapPsiState) (row : GapPsiRow) : Prop :=
  origin ≤ s.site ∧ s.site < row.site ∧ row.site ≤ origin + width ∧
    mask.testBit (row.site - origin) = true ∧
    ((mask >>> (s.site + 1 - origin)) % 2 ^ (row.site - (s.site + 1)) = 0) ∧
    GridCheck row.site.minFac row.bin ∧
    (100 < row.site → SignedBudget s.site (s.high - den * s.site) ∧
      SignedBudget row.site (den * row.site - s.low))

private def gapPsiNext (s : GapPsiState) (row : GapPsiRow) : GapPsiState :=
  ⟨row.site, s.low + lowerIncr row.site.minFac row.bin,
    s.high + upperIncr row.site.minFac row.bin⟩

private theorem gapPsiStep_bounds {origin width mask : ℕ} {s : GapPsiState} {row : GapPsiRow}
    (cert : CorrectPowerMask origin width mask) (state : GapPsiBounds s)
    (step : GapPsiStep origin width mask s row) : GapPsiBounds (gapPsiNext s row) := by
  obtain ⟨lo, mp, hi, marked, gap, log, _⟩ := step
  have pp : IsPrimePow row.site := by
    have atOrigin : origin ≤ row.site := lo.trans mp.le
    have hit := (cert (row.site - origin) (by omega)).mp marked
    rwa [Nat.add_sub_of_le atOrigin] at hit
  have eq := psi_primePower_step mp pp (emptyPowerGap_sound cert lo hi gap)
  have bounds := log_bounds (Nat.minFac_pos row.site) log
  unfold GapPsiBounds gapPsiNext
  dsimp only
  rw [eq, Nat.cast_add, Nat.cast_add, add_div, add_div]
  exact ⟨add_le_add state.1 bounds.1, add_le_add state.2 bounds.2⟩

private theorem endpoint_state {s : GapPsiState} {p : ℕ} (hs : GapPsiBounds s)
    (h : SignedBudget s.site (s.high - den * s.site) ∧
      SignedBudget p (den * p - s.low)) :
    psi s.site - s.site ≤ 0.81 * sqrt s.site ∧ (p : ℝ) - psi s.site ≤ 0.81 * sqrt p := by
  have dd : (0 : ℝ) < den := by exact_mod_cast (by decide : 0 < den)
  constructor
  · calc
      _ ≤ (s.high : ℝ) / den - (s.site : ℝ) := sub_le_sub_right hs.2 _
      _ = ((s.high : ℝ) - ((den * s.site : ℕ) : ℝ)) / den := by
        push_cast
        field_simp
      _ ≤ ((s.high - den * s.site : ℕ) : ℝ) / den :=
        div_le_div_of_nonneg_right (difference_le_nat_sub _ _) dd.le
      _ ≤ _ := signedBudget_sound h.1
  · calc
      _ ≤ (p : ℝ) - (s.low : ℝ) / den := sub_le_sub_left hs.1 _
      _ = (((den * p : ℕ) : ℝ) - (s.low : ℝ)) / den := by
        push_cast
        field_simp
      _ ≤ ((den * p - s.low : ℕ) : ℝ) / den :=
        div_le_div_of_nonneg_right (difference_le_nat_sub _ _) dd.le
      _ ≤ _ := signedBudget_sound h.2

/-- Verify an ordered chunk with one update for each prime-power jump. The only
error checks within each jump are at its two endpoints. -/
def replayPsiGaps (origin width mask : ℕ) : List GapPsiRow → GapPsiState → Option GapPsiState
  | [], s => some s
  | row :: rest, s =>
    if GapPsiStep origin width mask s row then
      replayPsiGaps origin width mask rest (gapPsiNext s row)
    else none

/-- The output state bounds ψ at the terminal point. The finite-sign certificate
covers every real point in the half-open interval before that point. -/
theorem replayPsiGaps_sound {origin width mask : ℕ} {data : List GapPsiRow} {s fin : GapPsiState}
    (cert : CorrectPowerMask origin width mask) (positive : 1 ≤ s.site) (state : GapPsiBounds s)
    (checked : replayPsiGaps origin width mask data s = some fin) :
    GapPsiBounds fin ∧ ∀ x : ℝ, (s.site : ℝ) ≤ x → 100 ≤ x → x < fin.site →
      |x - psi x| ≤ 0.81 * sqrt x := by
  induction data generalizing s with
  | nil =>
    simp only [replayPsiGaps, Option.some.injEq] at checked
    subst fin
    exact ⟨state, fun _ lo _ hi => False.elim (hi.not_ge lo)⟩
  | cons row rest ih =>
    simp only [replayPsiGaps] at checked
    split at checked
    · rename_i ok
      have nextPositive : 1 ≤ (gapPsiNext s row).site := positive.trans ok.2.1.le
      have updated := ih nextPositive (gapPsiStep_bounds cert state ok) checked
      refine ⟨updated.1, ?_⟩
      intro x lo hx hi
      by_cases early : x < row.site
      · obtain ⟨init, _, final, _, gap, _, budget⟩ := ok
        have row100 : 100 < row.site := by
          exact_mod_cast hx.trans_lt early
        have bounds := endpoint_state state (budget row100)
        exact psi_bound_of_endpoints positive (by norm_num) (by norm_num) lo early
          (emptyPowerGap_sound cert init final gap) bounds.1 bounds.2
      · exact updated.2 x (le_of_not_gt early) hx hi
    · contradiction

/-- Coverage of the finite range below the last certified site, together with
carry bounds at that site. -/
def VerifiedGapPsi (s : GapPsiState) : Prop :=
  GapPsiBounds s ∧ ∀ x : ℝ, 100 ≤ x → x < s.site → |x - psi x| ≤ 0.81 * sqrt x

/-- Join a checked prime-power chunk to the verified prefix. -/
theorem extendVerifiedGapPsi {origin width mask : ℕ} {data : List GapPsiRow}
    {s fin : GapPsiState} (cert : CorrectPowerMask origin width mask) (positive : 1 ≤ s.site)
    (old : VerifiedGapPsi s) (checked : replayPsiGaps origin width mask data s = some fin) :
    VerifiedGapPsi fin := by
  have step := replayPsiGaps_sound cert positive old.1 checked
  refine ⟨step.1, ?_⟩
  intro x hx stop
  rcases lt_or_ge x (s.site : ℝ) with left | right
  · exact old.2 x hx left
  · exact step.2 x right hx stop

end OppermannP2.ButheTransfer
