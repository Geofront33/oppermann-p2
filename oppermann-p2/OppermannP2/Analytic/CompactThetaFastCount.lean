import LegendreP2.CompletePrimeCounts

/-! A halving population count with a 128-bit packed base case.
The three packed stages reduce bytes independently. The terminal remainder
modulo 255 adds their counts because 256 is congruent to 1. -/

namespace OppermannP2.CompactThetaCount

open Finset LegendreP2.CompletePrimes

private def byte (x i : ℕ) : ℕ := (x >>> (8*i)) % 256

private theorem byte_div (x i : ℕ) : byte x i = (x/256^i)%256 := by
  simp only [byte, Nat.shiftRight_eq_div_pow, pow_mul]
  rfl

private theorem byte_zero (x : ℕ) : byte x 0 = x % 256 := by simp [byte_div]
private theorem byte_lt (x i : ℕ) : byte x i < 256 := Nat.mod_lt _ (by decide)

private theorem byte_succ (x i : ℕ) : byte x (i+1) = byte (x/256) i := by
  simp only [byte_div, Nat.div_div_eq_div_mul, pow_succ, mul_comm 256]

private theorem byte_shift (x k i : ℕ) : byte (x >>> (8*k)) i = byte x (k+i) := by
  simp only [byte, Nat.mul_add, Nat.shiftRight_add]

private theorem byte_mod {k i : ℕ} (hi : i < k) (x : ℕ) :
    byte (x % 256^k) i = byte x i := by
  rw [byte_div, byte_div, ← pow_mul_pow_sub 256 hi.le, Nat.mod_mul_right_div_self]
  apply Nat.mod_mod_of_dvd
  simpa using (pow_dvd_pow (256 : ℕ) (by omega : 1 ≤ k-i))

private theorem byte_and (x y i : ℕ) : byte (x &&& y) i = byte x i &&& byte y i := by
  change (((x &&& y) >>> (8*i)) % 2^8) = _
  simp only [byte, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

private theorem byte_add {x y i : ℕ} (fit : ∀ j ≤ i, byte x j + byte y j < 256) :
    byte (x+y) i = byte x i+byte y i := by
  induction i generalizing x y with
  | zero =>
    have h := fit 0 le_rfl
    simp only [byte_zero] at h ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt h]
  | succ i ih =>
    have h := fit 0 (Nat.zero_le _)
    rw [byte_zero, byte_zero] at h
    rw [byte_succ, Nat.add_div (by decide : 0 < 256), ite_eq_right h.not_ge, Nat.add_zero]
    rw [ih (fun j hj => by
      simpa only [← byte_succ] using fit (j+1) (Nat.succ_le_succ hj))]
    simp only [byte_succ]

private theorem and_mod_restrict (x c k : ℕ) (fit : c < 2^k) :
    x &&& c = (x % 2^k) &&& c := by
  have lim : x &&& c < 2^k := Nat.and_le_right.trans_lt fit
  calc
    _ = (x &&& c) % 2^k := (Nat.mod_eq_of_lt lim).symm
    _ = _ := by rw [Nat.and_mod_two_pow, Nat.mod_eq_of_lt fit]

private theorem byte_shift_and (x i s c : ℕ) (hs : s ≤ 8) (fit : c < 2^(8-s)) :
    byte (x >>> s) i &&& c = (byte x i >>> s) &&& c := by
  rw [and_mod_restrict (byte (x >>> s) i) c (8-s) fit]
  have small : 2^(8-s) ∣ 256 := by
    exact pow_dvd_pow 2 (by omega : 8-s ≤ 8)
  unfold byte
  rw [Nat.mod_mod_of_dvd _ small, ← Nat.shiftRight_add, add_comm s,
    Nat.shiftRight_add, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have split : (256 : ℕ) = 2^s * 2^(8-s) := by rw [← pow_add, Nat.add_sub_of_le hs]; decide
  rw [split, Nat.shiftRight_eq_div_pow, Nat.mod_mul_right_div_self]

private def stage (x shift mask : ℕ) : ℕ :=
  (x &&& mask) + ((x >>> shift) &&& mask)

private theorem stage_byte {mask shift c : ℕ} (s : shift ≤ 8) (fit : c < 2^(8-shift))
    (carry : c+c < 256) (m : ∀ i : Fin 16, byte mask i = c)
    (x : ℕ) {i : ℕ} (hi : i < 16) :
    byte (stage x shift mask) i = stage (byte x i) shift c := by
  have safe (j : ℕ) (hj : j ≤ i) :
      byte (x &&& mask) j + byte ((x >>> shift) &&& mask) j < 256 := by
    rw [byte_and, byte_and, m ⟨j,hj.trans_lt hi⟩]
    exact (Nat.add_le_add Nat.and_le_right Nat.and_le_right).trans_lt carry
  unfold stage
  rw [byte_add safe, byte_and, byte_and, m ⟨i,hi⟩, byte_shift_and x i _ _ s fit]

private abbrev mask55 : ℕ := 0x55555555555555555555555555555555
private abbrev mask33 : ℕ := 0x33333333333333333333333333333333
private abbrev mask0f : ℕ := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f

private def byteCounts128 (x : ℕ) : ℕ := stage (stage (stage x 1 mask55) 2 mask33) 4 mask0f

private theorem byteChecks : ∀ c : Fin 256,
    stage (stage (stage c 1 0x55) 2 0x33) 4 0x0f = byteCount c ∧ byteCount c ≤ 8 := by
  decide +kernel

private theorem byte_result (x : ℕ) {i : ℕ} (hi : i < 16) :
    byte (byteCounts128 x) i = byteCount (byte x i) := by
  have outer := stage_byte (mask := mask0f) (shift := 4) (c := 0x0f)
    (by decide) (by decide) (by decide) (by decide +kernel)
    (stage (stage x 1 mask55) 2 mask33) hi
  have middle := stage_byte (mask := mask33) (shift := 2) (c := 0x33)
    (by decide) (by decide) (by decide) (by decide +kernel) (stage x 1 mask55) hi
  have inner := stage_byte (mask := mask55) (shift := 1) (c := 0x55)
    (by decide) (by decide) (by decide) (by decide +kernel) x hi
  rw [byteCounts128, outer, middle, inner]
  exact (byteChecks ⟨byte x i, byte_lt x i⟩).1

private theorem byteCounts128_lt (x : ℕ) : byteCounts128 x < 256^16 := by
  unfold byteCounts128 stage
  exact (Nat.add_le_add Nat.and_le_right Nat.and_le_right).trans_lt
    (by decide +kernel : mask0f+mask0f < 256^16)

private theorem byteCount_le_eight (b : ℕ) (hb : b < 256) : byteCount b ≤ 8 :=
  (byteChecks ⟨b,hb⟩).2

private theorem rem255_byteSum {n x : ℕ} (fit : x < 256^n) :
    x % 255 = (∑ i ∈ range n, byte x i) % 255 := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by simpa using fit
    simp [this]
  | succ n ih =>
    have tail : x/256 < 256^n :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).2 (by simpa [pow_succ] using fit)
    have modTail : (256*(x/256)) % 255 = (x/256)%255 := by
      rw [← Nat.mod_mul_mod, show 256%255 = 1 by decide, one_mul]
    calc
      _ = (byte x 0 + (x/256))%255 := by
        conv_lhs => rw [← Nat.mod_add_div x 256, Nat.add_mod, modTail]
        rw [byte_zero, Nat.add_mod (x%256)]
      _ = (∑ i ∈ range (n+1), byte x i)%255 := by
        rw [sum_range_succ', Nat.add_comm _ (byte x 0), Nat.add_mod,
          Nat.add_mod (byte x 0), ih tail]
        simp only [byte_succ]

private theorem countBits_byteSum (k x : ℕ) :
    countBits k x = ∑ i ∈ range (2^k), byteCount (byte x i) := by
  induction k generalizing x with
  | zero =>
    simp [countBits, byte_zero, byteCount]
  | succ k ih =>
    rw [countBits, ih, ih, pow_succ, Nat.mul_two, sum_range_add]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have split : (2:ℕ)^(8*2^k) = 256^(2^k) := by rw [pow_mul]; rfl
      rw [split, byte_mod (mem_range.mp hi)]
    · apply sum_congr rfl
      intro i _
      rw [byte_shift]

/-- Three rounds of parallel bit operations reduce sixteen bytes at once. -/
def count128 (x : ℕ) : ℕ := byteCounts128 x % 255

theorem count128_eq (x : ℕ) : count128 x = countBits 4 x := by
  rw [count128, rem255_byteSum (byteCounts128_lt x), countBits_byteSum]
  change (∑ i ∈ range 16, byte (byteCounts128 x) i)%255 = ∑ i ∈ range 16, byteCount (byte x i)
  have e : ∑ i ∈ range 16, byte (byteCounts128 x) i = ∑ i ∈ range 16, byteCount (byte x i) :=
    sum_congr rfl (fun _ hi => byte_result x (mem_range.mp hi))
  rw [e]
  apply Nat.mod_eq_of_lt
  have lim := sum_le_card_nsmul (range 16) (fun i => byteCount (byte x i)) 8
    (fun i _ => byteCount_le_eight _ (byte_lt x i))
  exact lim.trans_lt (by decide)

private def countFrom128 : ℕ → ℕ → ℕ
  | 0, x => count128 x
  | k+1, x =>
      let width := 128*2^k
      countFrom128 k (x % 2^width) + countFrom128 k (x >>> width)

private theorem countFrom128_eq (k x : ℕ) : countFrom128 k x = countBits (k+4) x := by
  induction k generalizing x with
  | zero => exact count128_eq x
  | succ k ih =>
    rw [countFrom128, ih, ih, show k+1+4 = (k+4)+1 by omega]
    have h : countBits ((k+4)+1) x =
        countBits (k+4) (x%2^(8*2^(k+4))) + countBits (k+4) (x >>> (8*2^(k+4))) := rfl
    have e : 8*2^(k+4) = 128*2^k := by rw [pow_add]; ring
    rw [h,e]

/-- The verified replacement for the balanced byte table. -/
def fastCountBits (k x : ℕ) : ℕ :=
  if 4 ≤ k then countFrom128 (k-4) x else countBits k x

theorem fastCountBits_eq (k x : ℕ) : fastCountBits k x = countBits k x := by
  unfold fastCountBits
  split
  · rename_i h
    rw [countFrom128_eq, Nat.sub_add_cancel h]
  · rfl

#print axioms fastCountBits_eq

end OppermannP2.CompactThetaCount
