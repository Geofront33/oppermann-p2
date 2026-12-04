module

public import LegendreP2.DyadicBlockFirstMark

@[expose] public section

namespace LegendreP2.DyadicBlockMachine
open Finset BlockSieve DoubleMark

private theorem telescope (n z Y : ℕ) (c : ℕ→ℕ) (m : Monotone c) (k : ℕ) :
    markRange n z Y (c 0) (c k) = ∑i∈range k,markRange n z Y (c i) (c (i+1)) := by
  induction k with
  | zero => simp [markRange]
  | succ k ih =>
    rw [markRange_split _ _ _ (m (Nat.zero_le k)) (m (Nat.le_succ k)),ih,sum_range_succ]

/-- Aggregate independent whole-bit witnesses. Each witness covers exactly
its true clipped prime range and shares its normalization with its rivals. -/
theorem whole_mark_bound {n z Y : ℕ} (hY : z≤Y) (fee : ℕ→ℕ) {scale : ℝ}
    (rows : ∀ (i : ℕ), z / 4 ≤ i → i < (Y+3)/4 →
      (S:ℝ)*markRange n z Y (max z (4*i)) (min Y (4*i+4)) ≤ (fee i:ℝ)*scale) :
    (S:ℝ)*markRange n z Y z Y ≤ ((∑i∈Ico (z/4) ((Y+3)/4),fee i):ℕ)*scale := by
  let l:=z/4
  let k:=(Y+3)/4-l
  let c := fun j=>max z (min Y (4*(l+j)))
  have m : Monotone c := fun _ _ h => max_le_max_left z (min_le_min_left Y (by omega))
  have left : c 0=z := by dsimp [c,l]; omega
  have right : c k=Y := by dsimp [c,k,l]; omega
  have eq := telescope n z Y c m k
  rw [left,right] at eq
  rw [eq,mul_sum]
  have good (i : ℕ) (hi : i∈range k) :
      (S:ℝ)*markRange n z Y (c i) (c (i+1)) ≤ (fee (l+i):ℝ)*scale := by
    have ih:=mem_range.mp hi
    have l1 : c i=max z (4*(l+i)) := by dsimp [c,l,k] at *; omega
    have l2 : c (i+1)=min Y (4*(l+i)+4) := by dsimp [c,l,k] at *; omega
    rw [l1,l2]; apply rows <;> dsimp [k,l] at * <;> omega
  apply (sum_le_sum good).trans
  rw [←sum_mul,Nat.cast_sum]
  apply le_of_eq; congr 1
  have ioc := Finset.sum_Ico_eq_sum_range (fun i=> (fee i:ℝ)) l ((Y+3)/4)
  simpa only [k,l,Nat.add_comm] using ioc.symm

end LegendreP2.DyadicBlockMachine
