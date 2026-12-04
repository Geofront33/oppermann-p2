import OppermannP2.HalfTerminalQuadraticPackedSuffixCaps

/-! Compare all requested lanes with an affine upper bound using packed
arithmetic. The encoded values and the denominator use the same radix. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedAffineCheck

open LegendreP2.FiniteSieve.SimdWords

set_option Elab.async false

private def reverseRamp : ℕ → ℕ
  | 0 => 0
  | n+1 => n + radix*reverseRamp n

private theorem ramp_sum (n : ℕ) : reverseRamp n*(radix-1)+n = ones n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have geom : ones (n+1) = 1+radix*ones n := by
      simpa only [splat, one_mul] using splat_succ n 1
    have unit : (radix-1)+1 = radix := by decide
    rw [geom, ←ih, reverseRamp]
    have split := congrArg (n*·) unit
    rw [Nat.mul_add, Nat.mul_one] at split
    nlinarith only [split]

def ramp (n : ℕ) : ℕ := (ones n-n)/(radix-1)

private theorem ramp_eq (n : ℕ) : ramp n = reverseRamp n := by
  unfold ramp
  rw [←ramp_sum n, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by decide)]

private theorem ramp_digit {n i : ℕ} (live : i<n) (bounded : n≤256) :
    digit (ramp n) i = n-1-i := by
  rw [ramp_eq]
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have small : n < radix := (show n ≤ 256 by omega).trans_lt (by decide)
    cases i with
    | zero => simp [reverseRamp, digit_zero, Nat.mod_eq_of_lt small]
    | succ i =>
      rw [reverseRamp, digit_succ, Nat.add_mul_div_left _ _ (by decide : 0 < radix),
        Nat.div_eq_of_lt small, zero_add, ih (by omega) (by omega)]
      omega

/-- Encode the affine cap relative to its last lane. Checked add/sub makes
an invalid lane overflow or borrow reject the input. -/
def encode (n last : ℕ) (increment : ℤ) : Option ℕ :=
  let slope := ramp n*increment.natAbs
  if 0 ≤ increment then checkedSub n (splat n last) slope
  else checkedAdd n (splat n last) slope

theorem encode_digit {n last i encoded : ℕ} {increment : ℤ}
    (live : i<n) (bounded : n≤256) (endBound : last<radix) (small : increment.natAbs < 2^128)
    (accepted : encode n last increment = some encoded) :
    (digit encoded i : ℤ) = (last:ℤ)-((n-1-i:ℕ):ℤ)*increment := by
  have mul : digit (ramp n*increment.natAbs) i = (n-1-i)*increment.natAbs := by
    rw [digit_mul, ramp_digit live bounded]
    intro j near
    rw [ramp_digit (by omega : j<n) bounded]
    exact (Nat.mul_lt_mul_of_le_of_lt (by omega : n-1-j ≤ 256) small (by decide)).trans (by decide)
  have flat : digit (splat n last) i = last := by rw [digit_splat _ _ _ endBound, ite_eq_left live]
  unfold encode at accepted
  split at accepted
  next up =>
    obtain ⟨bound, eq⟩ := checkedSub_get accepted i
    rw [flat, mul] at bound eq
    rw [eq, Nat.cast_sub bound, Nat.cast_mul, Int.natAbs_of_nonneg up]
  next down =>
    rw [checkedAdd_get accepted i, flat, mul, Nat.cast_add, Nat.cast_mul]
    have negative : (increment.natAbs:ℤ) = -increment := by omega
    rw [negative]
    ring

def checkMasked (n mask physical scale last : ℕ) (increment : ℤ) : Bool :=
  let chosen := physical &&& mask
  match encode n last increment with
  | none => false
  | some caps =>
    fits n 128 chosen && packedWordsLE n (chosen*scale) (caps &&& mask)

theorem checkMasked_sound {n mask physical scale last i : ℕ} {increment : ℤ}
    (live : i<n) (bounded : n≤256) (endBound : last<radix) (small : increment.natAbs < 2^128)
    (scaleFit : scale<2^32) (selected : digit mask i = radix-1)
    (verified : checkMasked n mask physical scale last increment = true) :
    (scale:ℤ)*digit physical i ≤ (last:ℤ)-((n-1-i:ℕ):ℤ)*increment := by
  unfold checkMasked at verified
  split at verified
  case h_1 => contradiction
  case h_2 caps accepted =>
    obtain ⟨smallChosen, ordered⟩ := Bool.and_eq_true_iff.mp verified
    have keep (w : ℕ) : digit (w &&& mask) i = digit w i := by
      rw [digit_and, selected, radix, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (digit_lt w i)
    have left : digit ((physical &&& mask)*scale) i = digit physical i*scale := by
      rw [digit_mul, keep]
      intro j _
      have fit := fits_bound (by decide : 128≤width) smallChosen j
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le fit scaleFit.le (by decide)) (by decide)
    have cap := packedWordsLE_digit live ordered
    rw [left, keep] at cap
    rw [←encode_digit live bounded endBound small accepted, mul_comm]
    exact_mod_cast cap

#print axioms checkMasked_sound

end OppermannP2.HalfTerminalQuadratic.PackedAffineCheck
