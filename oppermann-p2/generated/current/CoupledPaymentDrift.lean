import ResidualAffineOps
import CoupledMarkPage

/-! Packed affine drifts for a contiguous page of physical addresses.
The same page can be used by every budget row of the given width. -/

namespace OppermannP2.CoupledLattice.Packed

open LegendreP2.FiniteSieve SimdWords Simd.Cache
open OppermannP2.HalfTerminalQuadratic (terminalHigh)
open CoupledSingleton (round32)

/-- Extract contiguous bit planes using a packed unit mask. -/
def addressPlanes (count word offset : ℕ) : ℕ → List ℕ
  | 0 => []
  | bits+1 => ((word >>> offset) &&& splat count 1) :: addressPlanes count word (offset+1) bits

private theorem low_shifted_digit {count word offset i : ℕ}
    (live : i<count) (offsetLive : offset<width) :
    digit ((word >>> offset) &&& splat count 1) i = (digit word i >>> offset)%2 := by
  rw [digit_and, digit_splat _ _ _ (by decide : 1<radix), ite_eq_left live]
  apply Nat.eq_of_testBit_eq
  intro bit
  by_cases zero : bit=0
  · subst bit
    rw [show ((digit word i >>> offset)%2).testBit 0 = (digit word i >>> offset).testBit 0 by
      simp only [Nat.testBit_zero, Nat.mod_mod]]
    simp only [digit, radix, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.add_zero, Nat.zero_add, show Nat.testBit 1 0=true by decide, Bool.and_true,
      offsetLive, show 0<width by decide, decide_true, Bool.true_and, Nat.add_comm offset]
  · have one : Nat.testBit 1 bit=false := Nat.testBit_eq_false_of_lt
      ((by decide : 1<2^1).trans_le (Nat.pow_le_pow_right (by decide) (show 1≤bit by omega)))
    change (digit (word >>> offset) i &&& 1).testBit bit =
      ((digit word i >>> offset) % (2^1)).testBit bit
    simp only [Nat.testBit_and, one, Bool.and_false, Nat.testBit_mod_two_pow,
      decide_eq_false (show ¬bit<1 by omega), Bool.false_and]

theorem addressPlanes_read {count word offset bits i : ℕ}
    (live : i<count) (inside : offset+bits≤width) :
    planeCoeff (addressPlanes count word offset bits) i = (digit word i >>> offset)%2^bits := by
  induction bits generalizing offset with
  | zero => simp only [addressPlanes, planeCoeff, pow_zero, Nat.mod_one]
  | succ bits ih =>
    rw [addressPlanes, planeCoeff, low_shifted_digit live (by omega), ih (by omega)]
    set x := digit word i >>> offset
    rw [show digit word i >>> (offset+1) = x/2 by
      rw [Nat.shiftRight_add]
      exact Nat.shiftRight_eq_div_pow x 1]
    rw [pow_succ, ←show 2*(2^bits)=2^bits*2 by ac_rfl]
    have bounded : x%2 + (x/2%2^bits)*2 < 2*2^bits := by
      have a := Nat.mod_lt x (by decide : 0<2)
      have b := Nat.mod_lt (x/2) (Nat.two_pow_pos bits)
      omega
    have split : x=x%2 + (x/2%2^bits)*2 + (2*2^bits)*(x/2/2^bits) := by
      calc
        x = x%2 + 2*(x/2) := (Nat.mod_add_div x 2).symm
        _ = x%2 + 2*(x/2%2^bits + 2^bits*(x/2/2^bits)) :=
          congrArg (fun y => x%2+2*y) (Nat.mod_add_div (x/2) (2^bits)).symm
        _ = _ := by ring
    symm
    nth_rewrite 1 [split]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bounded]

/-- Seed residuals are a descending affine progression. All rows of a
given width have the same intercept in absolute-address coordinates. -/
def seedDrift (rowWidth start count : ℕ) : ℕ :=
  splat count (33138+rowWidth-start) - blend count (ordinals 7) 0

private theorem direct_subtract {count word value i : ℕ} (hi : i<count)
    (valueSmall : value<radix) (wordFits : ∀ j, count≤j → digit word j=0)
    (bounded : ∀ j<count, digit word j≤value) :
    digit (splat count value-word) i = value-digit word i := by
  have le : ∀ j, digit word j ≤ digit (splat count value) j := by
    intro j
    rw [digit_splat _ _ _ valueSmall]
    split
    · exact bounded j (by assumption)
    · rw [wordFits j (by omega)]
  rw [digit_sub_noborrow le, digit_splat _ _ _ valueSmall, ite_eq_left hi]

theorem seedDrift_digit {rowWidth start count i : ℕ} (within : i<count) (fits : count≤128)
    (rowFit : rowWidth≤128) (stop : start+count≤33138+rowWidth+1) :
    digit (seedDrift rowWidth start count) i = 33138+rowWidth-(start+i) := by
  unfold seedDrift
  have ordinal {j : ℕ} (jLive : j<count) : digit (blend count (ordinals 7) 0) j=j := by
    rw [blend_eq, mix_get, ite_eq_left jLive, ordinals_get (by decide) (by omega)]
  rw [direct_subtract within (by
    exact (show 33138+rowWidth-start≤33266 by omega).trans_lt (by decide)) ?_ ?_, ordinal within]
  · omega
  · intro j outside
    rw [blend_eq, mix_get, ite_eq_right (not_lt_of_ge outside)]
    simp [digit]
  · intro j jLive
    rw [ordinal jLive]
    omega

/-- The rounded mark uses only a periodic distance of at most 31. -/
def stoppedDrift (rowWidth start count : ℕ) : ℕ :=
  let descending := splat count (160-start%32) - blend count (ordinals 7) 0
  let distance := descending &&& splat count 31
  splat count rowWidth+distance

theorem stoppedDrift_digit {rowWidth start count i : ℕ} (within : i<count) (fits : count≤128)
    (rowFit : rowWidth≤128) (scope : start+i+31≤34047) :
    digit (stoppedDrift rowWidth start count) i = rowWidth+(round32 (start+i)-(start+i)) := by
  let descending := splat count (160-start%32) - blend count (ordinals 7) 0
  have ord {j : ℕ} (h : j<count) : digit (blend count (ordinals 7) 0) j=j := by
    rw [blend_eq, mix_get, ite_eq_left h, ordinals_get (by decide) (by omega)]
  have dist {j : ℕ} (live : j<count) :
      digit (descending &&& splat count 31) j = (160-start%32-j)%32 := by
    rw [digit_and, digit_splat _ _ _ (by decide : 31<radix), ite_eq_left live]
    unfold descending
    rw [direct_subtract live (by exact (Nat.sub_le ..).trans_lt (by decide)) ?_ ?_, ord live]
    · exact Nat.and_two_pow_sub_one_eq_mod _ 5
    · intro k outside
      rw [blend_eq, mix_get, ite_eq_right (not_lt_of_ge outside)]
      simp [digit]
    · intro k present
      rw [ord present]
      omega
  change digit (splat count rowWidth+(descending &&& splat count 31)) i = _
  have small : rowWidth<radix := rowFit.trans_lt (by decide)
  rw [digit_add (fun j hj => by
    have live := hj.trans_lt within
    rw [digit_splat _ _ _ small, ite_eq_left live, dist live]
    exact (show rowWidth+(160-start%32-j)%32≤159 by omega).trans_lt (by decide)),
    digit_splat _ _ _ small, ite_eq_left within, dist within]
  unfold round32 terminalHigh
  rw [min_eq_right (by omega)]
  omega

end OppermannP2.CoupledLattice.Packed
