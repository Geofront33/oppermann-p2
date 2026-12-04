import OppermannP2.HalfGreavesHard
import OppermannP2.HalfGreavesGroups
import OppermannP2.HalfGreavesDensity

/-! Assemble a single Greaves row on the two actual half windows. This
module reads the same base table, small-prime mass bank, integer ceilings,
and repeated-prime word as the finite replay. -/

namespace OppermannP2.HalfGreaves

open Finset LegendreP2
open LegendreP2.Greaves (markSum cellMass strideTable)
open LegendreP2.Greaves.Bank (markedMass cell_le)
open LegendreP2.MarkBuckets (bucket total)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

noncomputable section

def replayMarkSum (Z Y : ℕ) (cost : ℕ→ℕ) : ℕ :=
  (∑ j ∈ range (2816-Z), Elementary.up (cost (Z+j)*markedMass (Z+j)) Grid.Q) +
    total (Y-2816) (fun j => cost (2816+j))

theorem markSum_le_replay (Z Y : ℕ) (cost : ℕ→ℕ) :
    markSum Grid.Q Z Y cost ≤ replayMarkSum Z Y cost := by
  unfold markSum replayMarkSum
  apply Nat.add_le_add_right
  apply sum_le_sum
  intro j hj
  have h : Z+j+1 ≤ 2816 := by have := mem_range.mp hj; omega
  have hh := Nat.mul_le_mul_left (cost (Z+j)) (cell_le h)
  unfold Elementary.up
  exact Nat.div_le_div_right (by omega)

def baseWord (lo bits : ℕ) : ℕ :=
  (-((Recurrence.compressedHard lo (32*bits-64)).neg 0)).toNat

theorem n_large_of_score {n lo hi : ℕ} (hlo : 1153 ≤ lo) (row : InFiniteScore lo hi n) :
    511 ≤ n := by
  by_contra! hs
  have hp := Nat.pow_le_pow_left (by omega : n+1 ≤ 512) 128
  rw [show 512 = (2:ℕ)^9 by decide, ← pow_mul, show 9*128=1152 by rfl] at hp
  exact ((Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 1152 < lo)).not_ge
    (row.1.trans hp))

private theorem n_large {n lo hi : ℕ} (hlo : 7040 ≤ lo) (row : InFiniteScore lo hi n) :
    511 ≤ n :=
  n_large_of_score (by omega) row

/-- The row now needs only actual marked-cell readouts and the displayed
directed integer margin. The rough base and all square deductions are
supplied by the reusable checked recurrence. -/
theorem row_of_cells_of_score_with_prefix (prefixError : MarkPrefixBound) {n lo hi bits : ℕ}
    (hlo : 2944 ≤ lo) (hhi : hi ≤ lo+128) (bitsMin : 4 ≤ bits) (bitsMax : bits ≤ 22)
    (row : InFiniteScore lo hi n) (cost : ℕ→ℕ)
    (prices : ∀ a ∈ ({n^2, n*(n+1)} : Finset ℕ),
      ∀ k, 128*bits ≤ k → k < hi-128 → ∀ p ∈ bucket k (k+1),
        markPrice Grid.Q n a p ((2:ℝ)^bits) (hi-128:ℕ) ≤ cost k)
    (margin : (0:ℤ) < ((baseWord lo bits*(hi-128-256)/(hi-128):ℕ):ℤ) -
      replayMarkSum (128*bits) (hi-128) cost - squareWords lo hi bits Grid.Q) :
    HoldsAt n := by
  have large : 511 ≤ n := n_large_of_score (by omega) row
  have ord : lo ≤ hi := by
    by_contra! h
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) h).not_ge (row.1.trans row.2)
  have square := squareWords_sound_of_score large (by omega) hhi (by omega) bitsMin (Q := Grid.Q) row
  have Bpos : 0 < baseWord lo bits := by
    by_contra! h
    have e : baseWord lo bits = 0 := by omega
    rw [e] at margin
    simp only [Nat.zero_mul, Nat.zero_div, Int.natCast_zero, zero_sub] at margin
    omega
  have Beq : ((baseWord lo bits:ℕ):ℤ) = -(Recurrence.hardTable lo (32*bits-64)).neg 0 := by
    unfold baseWord at Bpos ⊢
    rw [Recurrence.compressedHard_eq] at Bpos ⊢
    change 0 < (-(Recurrence.hardTable lo (32*bits-64)).neg 0).toNat at Bpos
    change ↑((-(Recurrence.hardTable lo (32*bits-64)).neg 0).toNat) =
      -(Recurrence.hardTable lo (32*bits-64)).neg 0
    exact Int.toNat_of_nonneg (by omega)
  apply row_of_words (B := baseWord lo bits) (D := replayMarkSum (128*bits) (hi-128) cost)
    (C := squareWords lo hi bits Grid.Q) (by omega) row (by omega) (by omega) (by decide)
    square.1 _ _ square.2 margin
  · intro a _
    have base := Recurrence.hardTable_base large (by omega : 1 ≤ lo) row (by omega : 2 ≤ bits) bitsMax a
    exact (by exact_mod_cast Beq : (baseWord lo bits:ℝ) = -((Recurrence.hardTable lo
      (32*bits-64)).neg 0:ℝ)).le.trans base
  · intro a ha
    have hm := markSum_sound_of_prefix prefixError (Q := Grid.Q) (n := n) (a := a) (Y := hi-128)
      (by decide) (by omega) (by omega) (by omega) cost (prices a ha)
    exact hm.trans (by exact_mod_cast markSum_le_replay (128*bits) (hi-128) cost)

theorem row_of_cells_of_score (theta : Theta4) (root : ThetaRoot) {n lo hi bits : ℕ}
    (hlo : 2944 ≤ lo) (hhi : hi ≤ lo+128) (bitsMin : 4 ≤ bits) (bitsMax : bits ≤ 22)
    (row : InFiniteScore lo hi n) (cost : ℕ→ℕ)
    (prices : ∀ a ∈ ({n^2, n*(n+1)} : Finset ℕ),
      ∀ k, 128*bits ≤ k → k < hi-128 → ∀ p ∈ bucket k (k+1),
        markPrice Grid.Q n a p ((2:ℝ)^bits) (hi-128:ℕ) ≤ cost k)
    (margin : (0:ℤ) < ((baseWord lo bits*(hi-128-256)/(hi-128):ℕ):ℤ) -
      replayMarkSum (128*bits) (hi-128) cost - squareWords lo hi bits Grid.Q) :
    HoldsAt n :=
  row_of_cells_of_score_with_prefix (mark_prefix_error theta root)
    hlo hhi bitsMin bitsMax row cost prices margin

theorem row_of_cells (theta : Theta4) (root : ThetaRoot) {n lo hi bits : ℕ}
    (hlo : 7040 ≤ lo) (hhi : hi ≤ lo+128) (bitsMin : 4 ≤ bits) (bitsMax : bits ≤ 22)
    (row : InFiniteScore lo hi n) (cost : ℕ→ℕ)
    (prices : ∀ a ∈ ({n^2, n*(n+1)} : Finset ℕ),
      ∀ k, 128*bits ≤ k → k < hi-128 → ∀ p ∈ bucket k (k+1),
        markPrice Grid.Q n a p ((2:ℝ)^bits) (hi-128:ℕ) ≤ cost k)
    (margin : (0:ℤ) < ((baseWord lo bits*(hi-128-256)/(hi-128):ℕ):ℤ) -
      replayMarkSum (128*bits) (hi-128) cost - squareWords lo hi bits Grid.Q) :
    HoldsAt n :=
  row_of_cells_of_score theta root (by omega) hhi bitsMin bitsMax row cost prices margin

/-- The first arithmetic margin from the patched replay, with the square
word computed directly in the kernel. -/
theorem first_margin_arithmetic :
    squareWords 7040 7168 9 Grid.Q = 2266065598 ∧
      ((785090807729 * (7168-128-256) / (7168-128) : ℕ) : ℤ) -
        727932588042 - (squareWords 7040 7168 9 Grid.Q : ℤ) = 26343397444 := by
  decide +kernel

end

end OppermannP2.HalfGreaves
