module

public import LegendreP2.ScoredSieveModel

@[expose] public section

namespace LegendreP2.ScoredSieve.Model
open Rosser.Groups.VectorWords FiniteSieve.SimdWords

/-- A half-open segment of little-endian packed digits. -/
def part (word off len : ℕ) := mix len (drop word off) 0

private theorem part_digit {word off len i : ℕ} (h : i<len) :
    digit (part word off len) i=digit word (off+i) := by
  simp only [part,mix_get,if_pos h,digit_drop]

/-- Verify the upper bound of every level in a closed interval with one
carry-checked subtraction. The physical words store the levels in reverse. -/
def maxOK (word l r bound : ℕ) :=
  let len:=r+1-l
  decide (l≤r ∧ r<levels ∧ bound<radix) &&
    (checkedSub len (splat len bound) (part word (rev levels r) len)).isSome

theorem maxOK_bound {word l r bound j : ℕ} (ok : maxOK word l r bound=true)
    (lo : l≤j) (hi : j≤r) : digit word (rev levels j)≤bound := by
  simp only [maxOK,Bool.and_eq_true,decide_eq_true_eq,Option.isSome_iff_exists] at ok
  obtain ⟨⟨_,cap,size⟩,c,hc⟩:=ok
  have pos : r-j<r+1-l:=by omega
  have le:=(checkedSub_get hc (r-j)).1
  rw [digit_splat _ _ _ size,if_pos pos,part_digit pos] at le
  rwa [show rev levels r+(r-j)=rev levels j by unfold rev;omega] at le

theorem normalized_le {Z l r bound j : ℕ} {w : Rosser.Groups.VectorWords.Words}
    (bt : DusartReduction.ButheTheta2) (theta : DyadicPrimeMass.Theta4)
    (done_ : run Z=some w) (cap : Z≤8192) {b : Bool}
    (h : maxOK (w.side b) l r bound=true) (lo : l≤j) (hi : j≤r) (x : ℝ) :
    relative (atThreshold Z x) b j≤Rosser.Groups.frac bound := by
  have endp : r<levels:=by
    have hd:=h
    simp only [maxOK,Bool.and_eq_true,decide_eq_true_eq] at hd
    exact hd.1.2.1
  have le:=physical bt theta done_ cap le_rfl (hi.trans_lt endp) b x
  have eq : state Z=w:=by simp [state,done_]
  rw [eq] at le
  exact le.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (maxOK_bound h lo hi)) (Nat.cast_nonneg _))

end LegendreP2.ScoredSieve.Model
