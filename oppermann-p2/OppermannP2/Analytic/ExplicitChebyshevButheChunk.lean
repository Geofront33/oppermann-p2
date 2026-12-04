import OppermannP2.Analytic.ExplicitChebyshevButhePrefix
import OppermannP2.Analytic.ExplicitChebyshevButheGrid

namespace OppermannP2.ExplicitChebyshevButhe

open Real Chebyshev LegendreP2.CompletePrimes
open private q lnLo lnHi lo_ln hi_ln log_dyadic_lower log_dyadic_upper
  bump primorial_step from OppermannP2.Analytic.ExplicitChebyshevSmall
open private flat_primorial flat_theta from OppermannP2.Analytic.ExplicitChebyshevButhePrefix

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000

abbrev logDen : ℕ := gridPrecision * q

structure ThetaState where
  prime : ℕ
  low : ℕ
  high : ℕ
  deriving DecidableEq

def StateBounds (s : ThetaState) : Prop :=
  (s.low : ℝ) / logDen ≤ log (primorial s.prime) ∧
  log (primorial s.prime) ≤ (s.high : ℝ) / logDen

def BothSigns (x : ℝ) : Prop :=
  0.05 * sqrt x < x - theta x ∧ x - theta x ≤ 1.95 * sqrt x

/-- A packed row gives the distance to the next prime and a fractional log bin. -/
private abbrev gapBase : ℕ := 256
private abbrev rowBase : ℕ := gapBase * gridPrecision

private def nextPrime (m row : ℕ) : ℕ := m + row % gapBase
private def rowBin (row : ℕ) : ℕ := row / gapBase
private def rowLog (p row : ℕ) : ℕ := p.log2 * gridPrecision + rowBin row

private def nextState (s : ThetaState) (row : ℕ) : ThetaState :=
  let p := nextPrime s.prime row
  let k := rowLog p row
  ⟨p, s.low + lnLo * k, s.high + lnHi * (k + 1)⟩

private abbrev CorrectMask (origin width mask : ℕ) : Prop :=
  ∀ i ≤ width, mask.testBit i = true ↔ (origin + i).Prime

private abbrev Gap (origin mask m p : ℕ) : Prop :=
  (mask >>> (m + 1 - origin)) % 2 ^ (p - (m + 1)) = 0

private abbrev Step (origin width mask : ℕ) (s : ThetaState) (row : ℕ) : Prop :=
  let p := nextPrime s.prime row
  let j := rowBin row
  origin ≤ s.prime ∧ s.prime < p ∧ p ≤ origin + width ∧ mask.testBit (p - origin) = true ∧
  Gap origin mask s.prime p ∧
  (p.log2 ≤ 24 ∧ j < gridPrecision ∧
    gridAt j ≤ normalized p p.log2 ∧ normalized p p.log2 < gridAt (j + 1)) ∧
  LowerBudget logDen s.prime s.high ∧ UpperBudget logDen p s.low

private theorem gap_sound {origin width mask m p : ℕ} (cert : CorrectMask origin width mask)
    (initial : origin ≤ m) (final : p ≤ origin + width) (gap : Gap origin mask m p) :
    ∀ t, m < t → t < p → ¬ t.Prime := by
  intro t lo hi pr
  have hit : mask.testBit (t - origin) = true := (cert _ (by omega)).mpr (by
    rwa [Nat.add_sub_of_le (initial.trans lo.le)])
  have ht := congrArg (fun z : ℕ => z.testBit (t - (m + 1))) gap
  have index : t - (m + 1) < p - (m + 1) := by omega
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    show m + 1 - origin + (t - (m + 1)) = t - origin by omega, hit] at ht
  simp [index] at ht

private theorem transition_bounds {origin width mask row : ℕ} {s : ThetaState}
    (cert : CorrectMask origin width mask) (state : StateBounds s)
    (good : Step origin width mask s row) : StateBounds (nextState s row) := by
  let p := nextPrime s.prime row
  let k := rowLog p row
  rcases good with ⟨initial, before, final, marked, hg, ⟨he, hj, hlo, hhi⟩, _, _⟩
  have pg : Gap origin mask s.prime p := hg
  have bp : s.prime < p := before
  have op : origin ≤ p := initial.trans bp.le
  have prime : p.Prime := by
    have p' := (cert (p - origin) (by
      have hf : p ≤ origin + width := final
      omega)).mp marked
    rwa [Nat.add_sub_of_le op] at p'
  have gap := gap_sound cert initial final pg
  have same : primorial (p - 1) = primorial s.prime :=
    flat_primorial (by omega) (Nat.sub_lt prime.pos (by decide)) gap
  have bumpEq := (primorial_step (p - 1)).symm
  rw [Nat.sub_add_cancel prime.one_lt.le, same] at bumpEq
  have eq : primorial p = primorial s.prime * p := by
    simpa only [bump, (smallPrime_spec p).mpr prime, ite_true] using bumpEq
  have logEq : log (primorial p : ℝ) = log (primorial s.prime : ℝ) + log (p : ℝ) := by
    rw [eq, Nat.cast_mul, log_mul (by exact_mod_cast primorial_ne_zero s.prime)
      (by exact_mod_cast prime.ne_zero)]
  have powers : 2 ^ k ≤ p ^ gridPrecision ∧ p ^ gridPrecision < 2 ^ (k + 1) :=
    powers_of_grid he hj hlo hhi
  have low := log_dyadic_lower prime.pos powers.1
  have high := log_dyadic_upper prime.pos powers.2.le
  have dl := mul_le_mul_of_nonneg_left lo_ln (Nat.cast_nonneg (α := ℝ) k)
  have dh := mul_le_mul_of_nonneg_left hi_ln (Nat.cast_nonneg (α := ℝ) (k + 1))
  have stepLo : ((lnLo * k : ℕ) : ℝ) / logDen ≤ log p := by
    norm_num [logDen, gridPrecision, lnLo, q] at low dl ⊢
    linarith only [low, dl]
  have stepHi : log p ≤ ((lnHi * (k + 1) : ℕ) : ℝ) / logDen := by
    norm_num [logDen, gridPrecision, lnHi, q] at high dh ⊢
    linarith only [high, dh]
  unfold StateBounds nextState
  change ((↑(s.low + lnLo * k) : ℝ) / logDen ≤ log (primorial p) ∧
    log (primorial p) ≤ (↑(s.high + lnHi * (k + 1)) : ℝ) / logDen)
  rw [logEq, Nat.cast_add, Nat.cast_add, add_div, add_div]
  exact ⟨add_le_add state.1 stepLo, add_le_add state.2 stepHi⟩

private theorem step_signs {origin width mask row : ℕ} {s : ThetaState} {x : ℝ}
    (cert : CorrectMask origin width mask) (positive : 1 ≤ s.prime) (state : StateBounds s)
    (good : Step origin width mask s row) (xl : (s.prime : ℝ) ≤ x) (xu : x < nextPrime s.prime row) :
    BothSigns x := by
  rcases good with ⟨initial, _, final, _, hg, _, lo, hi⟩
  have m1 : (1 : ℝ) ≤ s.prime := by exact_mod_cast positive
  have x1 := m1.trans xl
  have gap := gap_sound cert initial final hg
  have flat := flat_theta (by linarith only [x1]) xl xu gap
  have atM : theta (s.prime : ℝ) = log (primorial s.prime) := by
    rw [theta_eq_log_primorial, Nat.floor_natCast]
  have start := lower_sign_of_budget (by decide : 0 < logDen) (x := (s.prime : ℝ)) le_rfl
    (by exact_mod_cast Nat.le_succ s.prime) (by simpa only [atM] using state.2) lo
  have stop := upper_at_endpoint (by decide : 0 < logDen)
    (by simpa only [flat] using state.1 : (s.low : ℝ) / logDen ≤ theta x) hi
  refine ⟨?_, ?_⟩
  · have mono := sub_sqrt_mono (by norm_num : (0.05 : ℝ) ≤ 2) m1 xl
    rw [atM] at start
    rw [flat]
    linarith only [start, mono]
  · have mono := sub_sqrt_mono (by norm_num : (1.95 : ℝ) ≤ 2) x1 xu.le
    linarith only [stop, mono]

/-- Replay packed rows and compute the final log bounds. -/
def replayChunk (origin width mask : ℕ) : ℕ → ℕ → ThetaState → Option ThetaState
  | 0, packed, s => if packed = 0 then some s else none
  | n + 1, packed, s =>
      let row := packed % rowBase
      if Step origin width mask s row then
        replayChunk origin width mask n (packed / rowBase) (nextState s row)
      else none

theorem replayChunk_sound {origin width mask rows packed : ℕ} {s fin : ThetaState}
    (cert : CorrectMask origin width mask) (positive : 1 ≤ s.prime) (state : StateBounds s)
    (checked : replayChunk origin width mask rows packed s = some fin) :
    StateBounds fin ∧ ∀ x : ℝ, (s.prime : ℝ) ≤ x → x < fin.prime → BothSigns x := by
  induction rows generalizing packed s with
  | zero =>
    unfold replayChunk at checked
    split at checked
    · have works := Option.some.inj checked
      subst fin
      exact ⟨state, fun _ xl xu => False.elim (not_lt_of_ge xl xu)⟩
    · contradiction
  | succ n ih =>
    unfold replayChunk at checked
    dsimp only at checked
    split at checked
    · rename_i good
      let row := packed % rowBase
      have size : s.prime < (nextState s row).prime := good.2.1
      have updated := ih (positive.trans size.le) (transition_bounds cert state good) checked
      refine ⟨updated.1, ?_⟩
      intro x xl xu
      by_cases before : x < (nextState s row).prime
      · exact step_signs cert positive state good xl before
      · exact updated.2 x (le_of_not_gt before) xu
    · contradiction

/-- Certified signed estimates below a prime and certified log bounds at that prime. -/
def VerifiedThrough (s : ThetaState) : Prop :=
  StateBounds s ∧
  (∀ x : ℝ, 1 ≤ x → x < s.prime → 0.05 * sqrt x < x - theta x) ∧
  (∀ x : ℝ, 1427 ≤ x → x < s.prime → x - theta x ≤ 1.95 * sqrt x)

/-- Join one computational chunk to the already verified real interval. -/
theorem extend_verified {origin width mask rows packed : ℕ} {s fin : ThetaState}
    (mask_ok : CorrectMask origin width mask) (positive : 1 ≤ s.prime)
    (old : VerifiedThrough s)
    (checked : replayChunk origin width mask rows packed s = some fin) :
    VerifiedThrough fin := by
  have correct := replayChunk_sound mask_ok positive old.1 checked
  refine ⟨correct.1, ?_, ?_⟩
  · intro x hx xu
    rcases lt_or_ge x (s.prime : ℝ) with pre | new
    · exact old.2.1 x hx pre
    · exact (correct.2 x new xu).1
  · intro x hx xu
    rcases lt_or_ge x (s.prime : ℝ) with pre | new
    · exact old.2.2 x hx pre
    · exact (correct.2 x new xu).2

end OppermannP2.ExplicitChebyshevButhe
