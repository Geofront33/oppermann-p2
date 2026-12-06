import OppermannP2.HalfTerminalSharedShiftRuns
import LegendreP2.JointTerminalHadamard

/-! Evaluate a coarse read with a fixed previous charge over a contiguous
run of physical addresses. The local coordinate has no signed bias. -/

namespace OppermannP2.HalfTerminalQuadratic.Shared.FallbackRun

open LegendreP2.FiniteSieve.SimdWords
open LegendreP2.Joint (linear)
open LegendreP2.Joint.Packed (bias biasWord fastHadamard fastHadamard_get plainMul plainMul_get view)
open Packed (Frame)
open ShiftRuns (slice slice_digit)

private theorem bias_digit {K i : ℕ} (live : i<K) : digit (biasWord K) i = bias := by
  rw [biasWord, digit_splat _ _ _ (by decide), ite_eq_left live]

/-- Take the first `K` coordinates and remove their common signed offset. -/
def unbias (K coordinates : ℕ) : Option ℕ :=
  checkedSub K (slice 0 K coordinates) (biasWord K)

theorem unbias_at {K coordinates i w : ℕ} (live : i<K)
    (atCoordinate : view coordinates i = i) (done : unbias K coordinates = some w) :
    digit w i = i := by
  have entry := (checkedSub_get done i).2
  rw [slice_digit live, Nat.zero_add, bias_digit live] at entry
  unfold view at atCoordinate
  omega

private def descending (K coordinates : ℕ) (top : ℤ) : Option ℕ :=
  if 0 ≤ top ∧ top < 2^16 then
    checkedSub K (splat K top.toNat) coordinates
  else none

private theorem descending_at {K coordinates i w : ℕ} {top : ℤ} (live : i<K)
    (atCoordinate : digit coordinates i=i) (done : descending K coordinates top = some w) :
    (digit w i:ℤ) = top-i := by
  unfold descending at done
  split at done
  next gate =>
    have room : top.toNat < radix := by
      have small : top.toNat < 2^16 := by omega
      exact small.trans (by decide)
    obtain ⟨lower, word⟩ := checkedSub_get done i
    rw [atCoordinate, digit_splat _ _ _ room, ite_eq_left live] at lower word
    rw [word, Int.natCast_sub lower, Int.toNat_of_nonneg gate.1]
  next => contradiction

/-- A coarse read on address `first + i` at residual `t₀ - i`.
Each unbiased coordinate lane is `i`. The upper and lower forms each use
one checked lane product. -/
def value (K first cap : ℕ) (t₀ : ℤ) (coordinates : ℕ) (old base : Frame) (up : Bool) : Option ℕ := do
  if up then
    let coefficients ← descending K coordinates (t₀-cap)
    let before ← plainMul K (slice first K base.upper) cap
    let remaining ← fastHadamard K 16 (slice first K old.upper) coefficients
    let total ← checkedAdd K before remaining
    checkedAdd K (biasWord K) total
  else
    let coefficients ← descending K coordinates t₀
    let product ← fastHadamard K 16 (slice first K old.lower) coefficients
    checkedSub K (biasWord K) product

theorem value_at_of_checked {K first cap coordinates i w : ℕ} {t₀ : ℤ} {old base : Frame} {up : Bool}
    (live : i<K) (atCoordinate : digit coordinates i=i)
    (done : value K first cap t₀ coordinates old base up = some w) :
    view w i = fallback old.hard base.hard (first+i) cap (t₀-i) up := by
  cases up with
  | false =>
    simp only [value, Bool.false_eq_true, ite_false, bind, Option.bind_eq_some_iff] at done
    obtain ⟨coefficients, hcoefficients, product, hproduct, result⟩ := done
    obtain ⟨fit, word⟩ := checkedSub_get result i
    have coefficient := descending_at live atCoordinate hcoefficients
    rw [view, word, Int.natCast_sub fit, bias_digit live, fastHadamard_get hproduct live,
      Int.natCast_mul, slice_digit live, coefficient]
    have sign : 0 ≤ t₀-(i:ℤ) := coefficient ▸ Int.natCast_nonneg _
    simp only [fallback, Bool.false_eq_true, ite_false, Frame.hard]
    by_cases zero : t₀-(i:ℤ)=0
    · rw [zero]
      simp [linear]
    · rw [linear, ite_eq_right (by omega)]
      ring
  | true =>
    simp only [value, ite_true, bind, Option.bind_eq_some_iff] at done
    obtain ⟨coefficients, hcoefficients, before, hbefore, remaining, hremaining, total, htotal, result⟩ := done
    have coefficient := descending_at live atCoordinate hcoefficients
    have sign : 0 ≤ t₀-(cap:ℤ)-i := coefficient ▸ Int.natCast_nonneg _
    rw [view, checkedAdd_get result, bias_digit live, checkedAdd_get htotal,
      plainMul_get hbefore, fastHadamard_get hremaining live, slice_digit live, slice_digit live]
    push_cast
    rw [coefficient]
    simp only [fallback, ite_true, Frame.hard, linear, ite_eq_left (by omega : 0 ≤ (t₀-i)-(cap:ℤ))]
    ring

theorem value_at {K first cap coordinates i w : ℕ} {t₀ : ℤ} {old base : Frame} {up : Bool}
    (live : i<K) (atCoordinate : digit coordinates i=i) (_enough : (cap:ℤ) ≤ t₀-i)
    (done : value K first cap t₀ coordinates old base up = some w) :
    view w i = fallback old.hard base.hard (first+i) cap (t₀-i) up :=
  value_at_of_checked live atCoordinate done

theorem value_readPicked_at_of_checked {K first cap coordinates i w trim level : ℕ} {t₀ : ℤ}
    {old base : Frame} {up : Bool} (live : i<K) (atCoordinate : digit coordinates i=i)
    (done : value K first cap t₀ coordinates old base up = some w) :
    view w i = readPicked trim old.words base.hard false level cap (first+i) (t₀-i) up .coarse := by
  simpa only [readPicked, Bool.false_eq_true, ite_false, Frame.words] using
    value_at_of_checked live atCoordinate done

theorem value_readPicked_at {K first cap coordinates i w trim level : ℕ} {t₀ : ℤ}
    {old base : Frame} {up : Bool} (live : i<K) (atCoordinate : digit coordinates i=i)
    (enough : (cap:ℤ) ≤ t₀-i) (done : value K first cap t₀ coordinates old base up = some w) :
    view w i = readPicked trim old.words base.hard false level cap (first+i) (t₀-i) up .coarse := by
  simpa only [readPicked, Bool.false_eq_true, ite_false, Frame.words] using
    value_at live atCoordinate enough done

#print axioms unbias_at
#print axioms value_readPicked_at
#print axioms value_readPicked_at_of_checked

end OppermannP2.HalfTerminalQuadratic.Shared.FallbackRun
