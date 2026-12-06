import OppermannP2.Basic
import Mathlib.Data.Nat.Sqrt

namespace OppermannP2.D9VerifiedScore

/-- The endpoints are measured on the scale of four times the binary height. -/
def Covered (start stop : ℕ) : Prop :=
  ∀ {n : ℕ}, 2^start ≤ (n^2+2*n)^4 → (n^2+2*n)^4 < 2^stop → HoldsAt n

theorem ofSquare {start stop : ℕ}
    (bound : ∀ {n : ℕ}, 2^start ≤ ((n+1)^2-1)^4 → ((n+1)^2-1)^4 < 2^stop → HoldsAt n) :
    Covered start stop := by
  intro n lo hi
  have square : (n+1)^2=n^2+2*n+1 := by ring
  exact bound (by simpa only [square,Nat.add_sub_cancel] using lo)
    (by simpa only [square,Nat.add_sub_cancel] using hi)

theorem append {start seam nextStart stop : ℕ}
    (left : Covered start seam) (right : Covered nextStart stop) (touches : nextStart ≤ seam) :
    Covered start stop := by
  intro n lo hi
  by_cases earlier : (n^2+2*n)^4 < 2^seam
  · exact left lo earlier
  exact right (le_trans (Nat.pow_le_pow_right (by decide) touches) (le_of_not_gt earlier)) hi

theorem score_lower_of_root {height n : ℕ} (root : Nat.sqrt (2^height) ≤ n) :
    2^(4*height) ≤ (n^2+2*n)^4 := by
  have square : (n+1)^2=n^2+2*n+1 := by ring
  have past : (2:ℕ)^height < (n+1)^2 :=
    (Nat.lt_succ_sqrt' _).trans_le (Nat.pow_le_pow_left (Nat.succ_le_succ root) 2)
  rw [square] at past
  rw [Nat.mul_comm 4 height,pow_mul]
  exact Nat.pow_le_pow_left (by omega) 4

/-- Extend the checked scores using a tail beginning at a square-root endpoint. -/
theorem covered_to_unbounded {start stop height n : ℕ} (band : Covered start stop)
    (reaches : 4*height ≤ stop) (tail : ∀ {k : ℕ}, Nat.sqrt (2^height) ≤ k → HoldsAt k)
    (lower : 2^start ≤ (n^2+2*n)^4) : HoldsAt n := by
  by_cases later : Nat.sqrt (2^height) ≤ n
  · exact tail later
  have successor : n+1≤Nat.sqrt (2^height) := by omega
  have squareLe : (n+1)^2 ≤ (2:ℕ)^height :=
    (Nat.pow_le_pow_left successor 2).trans (Nat.sqrt_le' _)
  have square : (n+1)^2=n^2+2*n+1 := by ring
  rw [square] at squareLe
  have prior : (n^2+2*n)^4 < (2:ℕ)^(4*height) := by
    rw [Nat.mul_comm 4 height,pow_mul]
    exact Nat.pow_lt_pow_left (by omega) (by decide)
  exact band lower (prior.trans_le (Nat.pow_le_pow_right (by decide) reaches))

structure Band where
  start : ℕ
  stop : ℕ
  verified : Covered start stop

/-- Convert a band on the binary-height axis to its fourth-power score. -/
def heightBand (start stop : ℕ)
    (verified : ∀ {n : ℕ}, 2^start ≤ (n+1)^2-1 → (n+1)^2-1 < 2^stop → HoldsAt n) :
    Band :=
  ⟨4*start, 4*stop, ofSquare (by
    intro n lower upper
    rw [Nat.mul_comm 4 start, pow_mul] at lower
    rw [Nat.mul_comm 4 stop, pow_mul] at upper
    have lo : 2^start ≤ (n+1)^2-1 := by
      by_contra! h
      exact (not_le_of_gt (Nat.pow_lt_pow_left h (by decide))) lower
    have hi : (n+1)^2-1 < 2^stop := by
      by_contra! h
      exact (not_lt_of_ge (Nat.pow_le_pow_left h 4)) upper
    exact verified lo hi)⟩

/-- Use the integer square-root endpoints of a binary-height band. -/
def rootBand (start stop : ℕ)
    (verified : ∀ {n : ℕ}, Nat.sqrt (2^start) ≤ n → n < Nat.sqrt (2^stop) → HoldsAt n) :
    Band :=
  ⟨4*start, 4*stop, by
    intro n lower upper
    have lo : Nat.sqrt (2^start) ≤ n := by
      by_contra! h
      have square : (n+1)^2=n^2+2*n+1 := by ring
      have below : (n+1)^2 ≤ (2:ℕ)^start :=
        (Nat.pow_le_pow_left (Nat.succ_le_of_lt h) 2).trans (Nat.sqrt_le' _)
      rw [square] at below
      rw [Nat.mul_comm 4 start, pow_mul] at lower
      exact (not_le_of_gt (Nat.pow_lt_pow_left (by omega) (by decide))) lower
    have hi : n < Nat.sqrt (2^stop) := by
      by_contra! h
      exact (not_lt_of_ge (score_lower_of_root h)) upper
    exact verified lo hi⟩

theorem atHeight {start stop n : ℕ} (covered : Covered (4*start) (4*stop))
    (lo : 2^start ≤ (n+1)^2-1) (hi : (n+1)^2-1 < 2^stop) : HoldsAt n := by
  have square : (n+1)^2-1=n^2+2*n := by
    rw [show (n+1)^2=n^2+2*n+1 by ring, Nat.add_sub_cancel]
  refine covered ?_ ?_
  · rw [← square, Nat.mul_comm 4 start, pow_mul]
    exact Nat.pow_le_pow_left lo 4
  · rw [← square, Nat.mul_comm 4 stop, pow_mul]
    exact Nat.pow_lt_pow_left hi (by decide)

/-- An integer lies below or above every band in the certificate list. -/
def Outside (n : ℕ) (bands : List Band) : Prop :=
  ∀ band ∈ bands, (n^2+2*n)^4 < 2^band.start ∨ 2^band.stop ≤ (n^2+2*n)^4

theorem holdsAt_or_outside (n : ℕ) (bands : List Band) : HoldsAt n ∨ Outside n bands := by
  classical
  by_cases inside : ∃ band ∈ bands, 2^band.start ≤ (n^2+2*n)^4 ∧ (n^2+2*n)^4 < 2^band.stop
  · obtain ⟨band, _, left, right⟩ := inside
    exact Or.inl (band.verified left right)
  · refine Or.inr (fun band member => ?_)
    by_cases earlier : (n^2+2*n)^4 < 2^band.start
    · exact Or.inl earlier
    · exact Or.inr (le_of_not_gt fun right => inside ⟨band,member,le_of_not_gt earlier,right⟩)

private def Band.advance (frontier : ℕ) (band : Band) : ℕ :=
  if band.start ≤ frontier then max frontier band.stop else frontier

/-- Scan bands in order, advancing across proven overlaps or touching endpoints. -/
def frontier (start : ℕ) (bands : List Band) : ℕ :=
  bands.foldl Band.advance start

private theorem advance_covered {start current : ℕ} (known : Covered start current) (band : Band) :
    Covered start (band.advance current) := by
  unfold Band.advance
  split
  · rename_i touches
    by_cases proceeds : current ≤ band.stop
    · rw [max_eq_right proceeds]
      exact append known band.verified touches
    · simpa only [max_eq_left (by omega : band.stop ≤ current)] using known
  · exact known

private theorem frontier_covered {start current : ℕ} (known : Covered start current) (bands : List Band) :
    Covered start (frontier current bands) := by
  induction bands generalizing current with
  | nil => exact known
  | cons band rest ih =>
    exact ih (advance_covered known band)

theorem covered {start stop : ℕ} (bands : List Band) (reaches : stop ≤ frontier start bands) :
    Covered start stop := by
  have empty : Covered start start := fun lo hi => (not_lt_of_ge lo hi).elim
  intro n lo hi
  exact frontier_covered empty bands lo (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) reaches))

#print axioms ofSquare
#print axioms covered
#print axioms score_lower_of_root
#print axioms covered_to_unbounded
#print axioms holdsAt_or_outside

end OppermannP2.D9VerifiedScore
