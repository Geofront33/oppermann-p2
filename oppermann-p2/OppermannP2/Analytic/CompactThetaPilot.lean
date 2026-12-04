import OppermannP2.Analytic.CompactThetaCount
import OppermannP2.Analytic.CompactThetaFastCount
import OppermannP2.Analytic.ButheWideLogWords
import OppermannP2.Analytic.ButheCertificate.Block051

/-! A fixed-point carry and a checked segmented block above ten million. -/

namespace OppermannP2.CompactThetaCount

open Real Chebyshev
open OppermannP2.ButheTransfer
open OppermannP2.ExplicitChebyshevButhe (logDen)
open LegendreP2.CompletePrimes (bits bits_spec countBits limit)

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000

structure Carry where
  point : ℕ
  low : ℕ
  high : ℕ
  deriving DecidableEq

def Carry.Correct (s : Carry) : Prop :=
  (s.low : ℝ) / logDen ≤ theta s.point ∧ theta s.point ≤ (s.high : ℝ) / logDen

def Carry.next (s : Carry) (b count : ℕ) : Carry :=
  ⟨b, s.low+count*(wideLogWords s.point).1, s.high+count*(wideLogWords b).2⟩

/-- Verify the mixed endpoint errors using natural number arithmetic only. -/
abbrev Carry.Accepts (s t : Carry) : Prop :=
  1024*t.point*logDen ≤ 1024*s.low+s.point*logDen ∧
  1024*t.high ≤ (1024+1)*s.point*logDen

theorem Carry.next_sound {s : Carry} {b count : ℕ} (positive : 0 < s.point)
    (order : s.point ≤ b) (lowerExponent : s.point.log2 ≤ 36) (upperExponent : b.log2 ≤ 36)
    (state : s.Correct) (counted : (blockPrimes s.point b).card = count)
    (check : s.Accepts (s.next b count)) :
    (s.next b count).Correct ∧
      ∀ x : ℝ, (s.point : ℝ) ≤ x → x ≤ b → |theta x-x| ≤ x/1024 := by
  let t := s.next b count
  have start := wideLogWords_sound positive lowerExponent
  have stop := wideLogWords_sound (positive.trans_le order) upperExponent
  have advance := extend_theta_bounds positive order state.1 state.2 start.1 stop.2.1
  rw [counted] at advance
  have correct : t.Correct := by
    simpa [Carry.Correct, t, Carry.next, Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc] using advance
  refine ⟨correct, ?_⟩
  intro x hx hxb
  have D : 0 < (logDen : ℝ) := by exact_mod_cast (by decide : 0 < logDen)
  have first : (1024:ℝ)*(t.point:ℝ)*logDen ≤ 1024*(s.low:ℝ)+(s.point:ℝ)*logDen := by
    exact_mod_cast check.1
  have second : (1024:ℝ)*(t.high:ℝ) ≤ (1024+1)*(s.point:ℝ)*logDen := by
    exact_mod_cast check.2
  have low : (t.point:ℝ)-(s.low:ℝ)/logDen ≤ (s.point:ℝ)/1024 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<1024)).mpr
    apply (le_of_mul_le_mul_right _ D)
    rw [sub_mul, sub_mul, mul_right_comm ((s.low:ℝ)/logDen) 1024 logDen,
      div_mul_cancel₀ _ D.ne']
    nlinarith only [first]
  have high : (t.high:ℝ)/logDen-(s.point:ℝ) ≤ (s.point:ℝ)/1024 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<1024)).mpr
    apply (le_of_mul_le_mul_right _ D)
    rw [sub_mul, sub_mul, mul_right_comm ((t.high:ℝ)/logDen) 1024 logDen,
      div_mul_cancel₀ _ D.ne']
    nlinarith only [second]
  exact relative_cell hx hxb state.1 correct.2 low high

open Lean Elab Term in
elab "compactThetaBasis%" : term =>
  pure (LegendreP2.ProofNumeral.encode (bits % 2^16385) 1024)

def compactBasis : ℕ := compactThetaBasis%

theorem compactBasis_checked : bits % 2^16385 = compactBasis := by decide +kernel

/-- The same checked prefix covers every full segment of the compact range
including one with its right endpoint a few sites beyond 2^28. -/
theorem compactMask_correct {a width : ℕ} (start : 2 ≤ a)
    (separate : (a+width).sqrt < a) (top : a+width < 16385^2) :
    ∀ i ≤ width, (segmentPrimeMask a width compactBasis).testBit i = true ↔ (a+i).Prime := by
  apply segmentPrimeMask_spec start separate
  intro p hp
  have fit : p < 16385 := hp.trans_lt (Nat.sqrt_lt'.mpr top)
  have full : p < limit := fit.trans (by decide)
  rw [← compactBasis_checked]
  simpa only [Nat.testBit_mod_two_pow, fit, decide_true, Bool.true_and] using bits_spec full

theorem compactSegment_count {a k : ℕ} (start : 2 ≤ a)
    (separate : (a+8*2^k).sqrt < a) (top : a+8*2^k < 16385^2) :
    (blockPrimes a (a+8*2^k)).card =
      countBits k (segmentPrimeMask a (8*2^k) compactBasis >>> 1) :=
  block_count (compactMask_correct start separate top)

private def slice (origin mask a k : ℕ) : ℕ :=
  (mask >>> (a-origin)) % 2 ^ (8*2^k+1)

private theorem slice_count {origin width mask a k : ℕ}
    (correct : ∀ i ≤ width, mask.testBit i = true ↔ (origin+i).Prime)
    (left : origin ≤ a) (right : a+8*2^k ≤ origin+width) :
    (blockPrimes a (a+8*2^k)).card = countBits k (slice origin mask a k >>> 1) := by
  apply block_count
  intro i hi
  have fit : a-origin+i ≤ width := by omega
  have translate : origin+(a-origin+i)=a+i := by omega
  simp only [slice, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.lt_succ_of_le hi, decide_true, Bool.true_and]
  simpa only [translate] using correct _ fit

/-- A single verified bitmap can be sliced into blocks of different widths. -/
def checkBlock (origin width mask k : ℕ) (s : Carry) : Option Carry :=
  let t := s.next (s.point+8*2^k) (fastCountBits k (slice origin mask s.point k >>> 1))
  if origin ≤ s.point ∧ t.point ≤ origin+width ∧ 0 < s.point ∧
      s.point.log2 ≤ 36 ∧ t.point.log2 ≤ 36 ∧ s.Accepts t then some t
  else none

private theorem checkBlock_sound {origin width mask k : ℕ} {s t : Carry}
    (correct : ∀ i ≤ width, mask.testBit i = true ↔ (origin+i).Prime)
    (state : s.Correct) (pass : checkBlock origin width mask k s = some t) :
    s.point < t.point ∧ t.Correct ∧
      ∀ x : ℝ, (s.point : ℝ) ≤ x → x ≤ t.point → |theta x-x| ≤ x/1024 := by
  unfold checkBlock at pass
  dsimp only at pass
  split at pass
  · rename_i accepted
    rw [← Option.some.inj pass]
    obtain ⟨left, right, positive, loLog, hiLog, test⟩ := accepted
    have increase : s.point < s.point+8*2^k := by
      exact Nat.lt_add_of_pos_right (by positivity)
    have size := slice_count (a := s.point) (k := k) correct left right
    rw [← fastCountBits_eq] at size
    exact ⟨increase, Carry.next_sound positive increase.le loLog hiLog state size test⟩
  · contradiction

def replay (origin width mask : ℕ) : List ℕ → Carry → Option Carry
  | [], s => some s
  | k :: ks, s => (checkBlock origin width mask k s).bind (replay origin width mask ks)

theorem replay_sound {origin width mask : ℕ} {ks : List ℕ} {s t : Carry}
    (correct : ∀ i ≤ width, mask.testBit i = true ↔ (origin+i).Prime)
    (state : s.Correct) (pass : replay origin width mask ks s = some t) :
    s.point ≤ t.point ∧ t.Correct ∧
      ∀ x : ℝ, (s.point : ℝ) ≤ x → x < t.point → |theta x-x| ≤ x/1024 := by
  induction ks generalizing s with
  | nil =>
    have same := Option.some.inj pass
    subst t
    exact ⟨le_rfl, state, fun _ lo hi => (not_lt_of_ge lo hi).elim⟩
  | cons k ks ih =>
    cases next : checkBlock origin width mask k s with
    | none => simp [replay, next] at pass
    | some middle =>
      have more : replay origin width mask ks middle = some t := by
        simpa [replay, next] using pass
      obtain ⟨stepLt, hMiddle, first⟩ := checkBlock_sound correct state next
      obtain ⟨stepLe, hEnd, rest⟩ := ih hMiddle more
      refine ⟨stepLt.le.trans stepLe, hEnd, ?_⟩
      intro x lo hi
      rcases le_or_gt x (middle.point : ℝ) with earlier | later
      · exact first x lo earlier
      · exact rest x later.le hi

def pilotStart : Carry := ⟨10000019, 409400741250593530608, 409405665531788179136⟩

theorem pilotStart_correct : pilotStart.Correct := by
  have old := OppermannP2.ExplicitChebyshevButhe.through_151.1
  rw [OppermannP2.ExplicitChebyshevButhe.StateBounds] at old
  rw [Carry.Correct, theta_eq_log_primorial, Nat.floor_natCast]
  exact old

theorem pilot_prime_count : (blockPrimes 10000019 10004115).card = 250 := by
  calc
    _ = countBits 9 (segmentPrimeMask 10000019 (8*2^9) compactBasis >>> 1) :=
      compactSegment_count (a := 10000019) (k := 9) (by decide) (by decide +kernel) (by decide)
    _ = 250 := by decide +kernel

def pilotEnd : Carry := pilotStart.next 10004115 250

/-- Both signed endpoint tests reduce to exact integer comparisons. -/
theorem pilot_margin :
    1024*pilotEnd.point*logDen + 785*1024*logDen ≤ 1024*pilotStart.low+pilotStart.point*logDen ∧
    1024*pilotEnd.high + 10499*1024*logDen ≤ (1024+1)*pilotStart.point*logDen := by
  decide +kernel

theorem pilotVerified :
    pilotEnd.Correct ∧
      ∀ x : ℝ, (10000019 : ℝ) ≤ x → x ≤ 10004115 → |theta x-x| ≤ x/1024 := by
  have margins := pilot_margin
  have accepted : pilotStart.Accepts pilotEnd := ⟨by omega, by omega⟩
  exact Carry.next_sound (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    pilotStart_correct pilot_prime_count accepted

/-- The first compact block, including both real endpoints. -/
theorem quartic_pilot {x : ℝ} (start : 10000019 ≤ x) (stop : x ≤ 10004115) :
    |theta x-x| ≤ 151.3*x/(log x)^4 := by
  apply quartic_of_relative ((by norm_num : (1:ℝ) < 10000019).trans_le start)
    (stop.trans (by norm_num))
  exact pilotVerified.2 x start stop

private abbrev batchWidth : ℕ := 8 * 4096
private abbrev batchBlocks : List ℕ := List.replicate 8 9

open Lean Elab Term in
elab "compactThetaBatchMask%" : term =>
  pure (LegendreP2.ProofNumeral.encode (segmentPrimeMask 10000019 batchWidth compactBasis) 1024)

private def batchMask : ℕ := compactThetaBatchMask%

private theorem batchMask_checked : segmentPrimeMask 10000019 batchWidth compactBasis = batchMask := by
  decide +kernel

private theorem batchMask_correct :
    ∀ i ≤ batchWidth, batchMask.testBit i = true ↔ (10000019+i).Prime := by
  rw [← batchMask_checked]
  exact compactMask_correct (by decide) (by decide +kernel) (by decide)

open Lean Elab Term in
elab "compactThetaBatchCarry%" : term => do
  let some state := replay 10000019 batchWidth batchMask batchBlocks pilotStart
    | throwError "The compact quartic replay did not accept its endpoint tests"
  return mkApp3 (mkConst ``Carry.mk) (toExpr state.point) (toExpr state.low) (toExpr state.high)

def pilotBatchEnd : Carry := compactThetaBatchCarry%

private theorem pilotBatch_replayed :
    replay 10000019 batchWidth batchMask batchBlocks pilotStart = some pilotBatchEnd := by
  decide +kernel

theorem pilotBatch_point : pilotBatchEnd.point = 10032787 := by decide +kernel

theorem pilotBatchVerified :
    pilotBatchEnd.Correct ∧
      ∀ x : ℝ, (10000019 : ℝ) ≤ x → x < 10032787 → |theta x-x| ≤ x/1024 := by
  have verified := replay_sound batchMask_correct pilotStart_correct pilotBatch_replayed
  simpa only [pilotStart, pilotBatch_point, Nat.cast_ofNat] using verified.2

/-- A single segmented bitmap certifies eight consecutive blocks. -/
theorem quartic_pilot_batch {x : ℝ} (start : 10000019 ≤ x) (stop : x < 10032787) :
    |theta x-x| ≤ 151.3*x/(log x)^4 := by
  refine quartic_of_relative ((by norm_num : (1:ℝ) < 10000019).trans_le start)
    (stop.le.trans (by norm_num)) (pilotBatchVerified.2 x start stop)

#print axioms pilot_prime_count
#print axioms pilotVerified
#print axioms quartic_pilot
#print axioms quartic_pilot_batch

end OppermannP2.CompactThetaCount
