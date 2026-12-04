import OppermannP2.HalfGreavesReducedWords
import OppermannP2.HalfGreavesPilotArithmetic

/-! Row-parametric mark-sum arithmetic. It reuses the checked sieve bank
and its sorted-bin proof. The kernel can replay short independent chunks. -/

namespace OppermannP2.HalfGreaves.Reduced

open Finset LegendreP2
open LegendreP2.FiniteSieve (tailScan)
open LegendreP2.FiniteSieve.SimdReciprocal (allBins)
open LegendreP2.Greaves.Bank (markedMass)
open private bankLow bankLow_sum bank_unique from OppermannP2.HalfGreavesPilotArithmetic

noncomputable section

def lowPart (f : ℕ → ℕ) (Z a n : ℕ) : ℕ := bankLow f (Z+a) n allBins

theorem lowPart_sum (f : ℕ → ℕ) (Z a n : ℕ) :
    lowPart f Z a n = ∑ j ∈ range n, Elementary.up
      (f (Z+a+j)*markedMass (Z+a+j)) Grid.Q :=
  bankLow_sum f (Z+a) n allBins bank_unique

private theorem low_add (f : ℕ → ℕ) (Z a m n : ℕ) :
    lowPart f Z a (m+n) = lowPart f Z a m + lowPart f Z (a+m) n := by
  simp only [lowPart_sum, sum_range_add, Nat.add_assoc]

def highAcc (f : ℕ → ℕ) (a : ℕ) : ℕ → (ℕ×ℕ) → ℕ×ℕ
  | 0, s => s
  | n+1, s =>
    let t := highAcc f (a+1) n s
    let mx := max (f (2816+a)) t.1
    (mx, t.2 + Elementary.up mx (2816+a))

private theorem high_add (f : ℕ → ℕ) (a m n : ℕ) (s : ℕ×ℕ) :
    highAcc f a (m+n) s = highAcc f a m (highAcc f (a+m) n s) := by
  induction m generalizing a with
  | zero => simp [highAcc]
  | succ m ih =>
    rw [show m+1+n=(m+n)+1 by omega, highAcc, highAcc, ih]
    rw [show a+1+m=a+(m+1) by omega]

theorem high_spec (f : ℕ → ℕ) (a n : ℕ) :
    highAcc f a n (0,0) = tailScan (fun j => f (2816+j)) a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [highAcc, tailScan, ih]

theorem joinLow {f : ℕ → ℕ} {Z a m n l r : ℕ}
    (x : lowPart f Z a m = l) (y : lowPart f Z (a+m) n = r) :
    lowPart f Z a (m+n) = l+r := by rw [low_add, x, y]

theorem joinHigh {f : ℕ → ℕ} {a m n : ℕ} {base mid sum : ℕ×ℕ}
    (x : highAcc f (a+m) n base = mid) (y : highAcc f a m mid = sum) :
    highAcc f a (m+n) base = sum := by rw [high_add, x, y]

def closeTail (t : ℕ×ℕ) : ℕ := t.2 + Elementary.up (400000*t.1) ((69*22)^3)

private theorem closeTail_spec (f : ℕ→ℕ) (k : ℕ) {t : ℕ×ℕ}
    (h : tailScan (fun j => f (2816+j)) 0 k = t) :
    MarkBuckets.total k (fun j => f (2816+j)) = closeTail t :=
  (BuchstabTwoCut.highFee_eq k f).symm.trans (congrArg closeTail h)

private theorem low_zero (f : ℕ→ℕ) (Z n : ℕ) :
    lowPart f Z 0 n = ∑ j ∈ range n, Elementary.up
      (f (Z+j)*markedMass (Z+j)) Grid.Q := by
  simpa only [Nat.add_zero] using lowPart_sum f Z 0 n

theorem markWord (f : ℕ → ℕ) (Z Y : ℕ) {L : ℕ} {T : ℕ×ℕ}
    (low : lowPart f Z 0 (2816-Z) = L)
    (high : highAcc f 0 (Y-2816) (0,0) = T) :
    replayMarkSum Z Y f = L+closeTail T :=
  congrArg₂ Nat.add ((low_zero f Z _).symm.trans low)
    (closeTail_spec f _ ((high_spec f 0 _).symm.trans high))

end

end OppermannP2.HalfGreaves.Reduced
