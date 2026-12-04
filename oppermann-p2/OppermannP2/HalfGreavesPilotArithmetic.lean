import OppermannP2.HalfGreavesPilotData
import LegendreP2.TwoCutNumeric

/-! Checked mark total for the reduced first-row replay. The two sums are
split into short exact arithmetic proofs over the checked packet words
and the archived complete reciprocal-prime bank. -/

namespace OppermannP2.HalfGreaves.Pilot

open Finset LegendreP2
open LegendreP2.FiniteSieve (tailScan)
open LegendreP2.Greaves.Bank (markedMass)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open private n_large from OppermannP2.HalfGreavesRow

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

noncomputable section

noncomputable def cost (k : ℕ) : ℕ :=
  let j := (k-Z)/256
  quotePrice j k (packetState j)

theorem cost_eq {k : ℕ} (hk : Z ≤ k) (hy : k < Y) : price k = cost k := by
  have hl : (k-Z)/256 < 23 := by change k < 7040 at hy; change (k-1152)/256 < 23; omega
  exact quote_eq hk hy rfl (packetTrace _ hl)

open LegendreP2.FiniteSieve (ReciprocalBin)
open LegendreP2.FiniteSieve.SimdReciprocal (allBins)
open LegendreP2.Greaves.Bank (span numbers highMass)

private def weightedBin (f : ℕ→ℕ) (b : ReciprocalBin) : ℕ :=
  Elementary.up (f b.score*(b.count+highMass b.mass)) Grid.Q

private def bankLow (f : ℕ→ℕ) (a n : ℕ) : List ReciprocalBin → ℕ
  | [] => 0
  | b::bs => (if a ≤ b.score ∧ b.score < a+n then weightedBin f b else 0) + bankLow f a n bs

private theorem span_absent (k : ℕ) (bs : List ReciprocalBin)
    (h : k ∉ bs.map ReciprocalBin.score) : span k (k+1) bs = (0,0) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have n : ¬(k ≤ b.score ∧ b.score < k+1) := fun p => h.1 (by omega)
    simp only [span, ih h.2, ite_eq_right n]

private def cellWith (f : ℕ→ℕ) (k : ℕ) (bs : List ReciprocalBin) : ℕ :=
  let x := span k (k+1) bs
  Elementary.up (f k*(x.1+highMass x.2)) Grid.Q

private theorem cellWith_cons (f : ℕ→ℕ) (k : ℕ) (b : ReciprocalBin) (bs : List ReciprocalBin)
    (h : b.score ∉ bs.map ReciprocalBin.score) :
    cellWith f k (b::bs) = cellWith f k bs + if k=b.score then weightedBin f b else 0 := by
  by_cases hit : k=b.score
  · subst k
    have h0 : highMass 0 = 0 := by decide
    have z0 : Elementary.up 0 Grid.Q = 0 := by decide
    simp only [cellWith, span, span_absent _ _ h, h0, z0, weightedBin, le_refl,
      Nat.lt_succ_self, and_true, ite_true, zero_add, add_zero, mul_zero]
  · have no : ¬(k ≤ b.score ∧ b.score < k+1) := fun p => hit (by omega)
    simp only [cellWith, span, ite_eq_right no, ite_eq_right hit, add_zero]

private theorem selected_sum (a n k amount : ℕ) :
    (∑ j ∈ range n, if a+j=k then amount else 0) =
      if a≤k ∧ k<a+n then amount else 0 := by
  by_cases hk : a≤k ∧ k<a+n
  · rw [ite_eq_left hk]
    have e : a+(k-a)=k := Nat.add_sub_of_le hk.1
    have ii : k-a ∈ range n := mem_range.mpr (by omega)
    rw [sum_eq_single_of_mem (k-a) ii]
    · simp [e]
    · intro j _ hj
      exact ite_eq_right (by omega)
  · rw [ite_eq_right hk]
    exact sum_eq_zero (fun j hj => ite_eq_right (by have := mem_range.mp hj; omega))

private theorem bankLow_sum (f : ℕ→ℕ) (a n : ℕ) (bs : List ReciprocalBin)
    (h : (bs.map ReciprocalBin.score).Nodup) :
    bankLow f a n bs = ∑ j ∈ range n, cellWith f (a+j) bs := by
  induction bs with
  | nil =>
    have h0 : highMass 0 = 0 := by decide
    have z0 : Elementary.up 0 Grid.Q = 0 := by decide
    simp only [bankLow, cellWith, span, h0, z0, add_zero, mul_zero, sum_const_zero]
  | cons b bs ih =>
    have nd := List.nodup_cons.mp h
    simp only [bankLow, cellWith_cons _ _ _ _ nd.1, sum_add_distrib, selected_sum, ← ih nd.2]
    omega

private def strictlyIncreasing : List ℕ → Bool
  | [] => true
  | [_] => true
  | a::b::rest => decide (a<b) && strictlyIncreasing (b::rest)

private theorem strictlyIncreasing_sound (l : List ℕ) (h : strictlyIncreasing l = true) :
    l.IsChain (· < ·) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b rest =>
      simp only [strictlyIncreasing, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [List.isChain_cons_cons]
      exact ⟨h.1, ih h.2⟩

set_option maxHeartbeats 0 in
private theorem bank_unique : (allBins.map ReciprocalBin.score).Nodup := by
  have ordered : strictlyIncreasing (allBins.map ReciprocalBin.score) = true := by decide +kernel
  have chain := strictlyIncreasing_sound _ ordered
  exact (List.isChain_iff_pairwise.mp chain).imp (fun h => Nat.ne_of_lt h)

def lowPart (a n : ℕ) : ℕ := bankLow cost (Z+a) n allBins

theorem lowPart_sum (a n : ℕ) :
    lowPart a n = ∑ j ∈ range n, Elementary.up
      (cost (Z+a+j)*markedMass (Z+a+j)) Grid.Q := by
  exact bankLow_sum cost (Z+a) n allBins bank_unique

private theorem low_add (a m n : ℕ) : lowPart a (m+n) = lowPart a m + lowPart (a+m) n := by
  simp only [lowPart_sum, sum_range_add, Nat.add_assoc]

def highAcc (a : ℕ) : ℕ → (ℕ×ℕ) → ℕ×ℕ
  | 0, s => s
  | n+1, s =>
    let t := highAcc (a+1) n s
    let mx := max (cost (2816+a)) t.1
    (mx, t.2 + Elementary.up mx (2816+a))

private theorem high_add (a m n : ℕ) (s : ℕ×ℕ) :
    highAcc a (m+n) s = highAcc a m (highAcc (a+m) n s) := by
  induction m generalizing a with
  | zero => simp [highAcc]
  | succ m ih =>
    rw [show m+1+n=(m+n)+1 by omega, highAcc, highAcc, ih]
    rw [show a+1+m=a+(m+1) by omega]

theorem high_spec (a n : ℕ) :
    highAcc a n (0,0) = tailScan (fun j => cost (2816+j)) a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [highAcc, tailScan, ih]

theorem joinLow {a m n l r : ℕ} (x : lowPart a m = l) (y : lowPart (a+m) n = r) :
    lowPart a (m+n) = l+r := by rw [low_add, x, y]

theorem joinHigh {a m n : ℕ} {base mid sum : ℕ×ℕ}
    (x : highAcc (a+m) n base = mid) (y : highAcc a m mid = sum) :
    highAcc a (m+n) base = sum := by rw [high_add, x, y]


end
end OppermannP2.HalfGreaves.Pilot
