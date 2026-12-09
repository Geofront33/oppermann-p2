import Mathlib.Tactic.Ring

/-! Low scores use a common stage across translated rows. High scores use
just the physical address once the common split has been crossed. -/

namespace OppermannP2.FiniteFeeChord

def shiftedAddress (reference lo k : ℕ) : ℕ := reference+2-lo+k

def nextLattice (s : ℕ) : ℕ := 32*((s+31)/32)

def eligible (reference trim lo k v : ℕ) : Prop :=
  v ≤ k ∧ 2*v ≤ lo+32+trim ∧
    nextLattice (shiftedAddress reference lo k) ≤ reference+2-trim-(v-2*trim)

theorem low_eligible_of_room {reference trim lo k v split : ℕ}
    (geometry : lo ≤ reference) (room : 2*split+32 ≤ lo+trim)
    (initialRoom : split+32+trim ≤ lo) (head : k < split) :
    eligible reference trim lo k v ↔ v ≤ k := by
  unfold eligible shiftedAddress nextLattice
  omega

theorem high_eligible_of_room {reference trim lo k v split : ℕ}
    (room : 2*split ≤ lo+32+trim) (tail : split ≤ k) (stage : v ≤ split) :
    eligible reference trim lo k v ↔
      nextLattice (shiftedAddress reference lo k) ≤ reference+2-trim-(v-2*trim) := by
  unfold eligible
  omega

theorem shifted_rows {reference lo j k : ℕ} (live : lo+32*j ≤ reference) :
    shiftedAddress reference (lo+32*j) k+32*j=shiftedAddress reference lo k ∧
      nextLattice (shiftedAddress reference (lo+32*j) k)+32*j=
        nextLattice (shiftedAddress reference lo k) := by
  unfold shiftedAddress nextLattice
  omega

theorem score_range_of_bits {n first past : ℕ} (start : (2:ℕ)^first ≤ n^2+2*n)
    (finish : n^2+2*n < (2:ℕ)^past) :
    (2:ℕ)^(64*first) ≤ (n+1)^128 ∧ (n+1)^128 ≤ 2^(64*past) := by
  have square : (n+1)^2=n^2+2*n+1 := by ring
  have lower : (2:ℕ)^first ≤ (n+1)^2 := by rw [square]; exact start.trans (Nat.le_succ _)
  have upper : (n+1)^2 ≤ (2:ℕ)^past := square.trans_le (Nat.succ_le_of_lt finish)
  have left := Nat.pow_le_pow_left lower 64
  have right := Nat.pow_le_pow_left upper 64
  rw [←pow_mul,←pow_mul,show 2*64=128 by decide,mul_comm first 64] at left
  rw [←pow_mul,←pow_mul,show 2*64=128 by decide,mul_comm past 64] at right
  exact ⟨left,right⟩

#print axioms low_eligible_of_room
#print axioms high_eligible_of_room
#print axioms shifted_rows
#print axioms score_range_of_bits

end OppermannP2.FiniteFeeChord
