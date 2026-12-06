import OppermannP2.HalfTerminalFiveAffineSlice
import OppermannP2.HalfTerminalFiveCheckpointSound
import OppermannP2.HalfTerminalFiveObservation

/-! A contiguous run of marking scores can share a single physical checkpoint. -/

namespace OppermannP2.HalfTerminalFive

open LegendreP2 LegendreP2.FiniteSieve LegendreP2.Cutpoints
open LegendreP2.FiniteSieve.SimdWords (digit)
open HalfTerminalQuadratic (terminalHigh)

theorem stageLevel_eq_score (i : ℕ) : stageLevel i = if i = 0 then 0 else Layout.level i := by
  cases i with
  | zero => rfl
  | succ _ => simp only [stageLevel,Layout.group_score,Nat.succ_ne_zero,ite_false]

def MarkQuote (A n hi p fee : ℕ) : Prop :=
  (p:ℝ)*((Grid.Q:ℝ)/HalfJoint.«width» n)*HalfJoint.localFee n A p 8192 (2*hi:ℕ)
    (hi-416:ℕ)/(hi-416:ℕ) ≤ fee

def QuoteBlock (lo hi first past : ℕ) (fee : ℕ → ℕ) : Prop :=
  ∀ {n A p : ℕ}, 511 ≤ n → InFiniteScore lo hi n → p.Prime → 8192 ≤ p →
    (p:ℝ) < edge (hi-416:ℕ) → first ≤ smallScore p → smallScore p < past →
    MarkQuote A n hi p (fee (smallScore p))

theorem QuoteBlock.join {lo hi first mid past : ℕ} {fee : ℕ → ℕ}
    (left : QuoteBlock lo hi first mid fee) (right : QuoteBlock lo hi mid past fee) :
    QuoteBlock lo hi first past fee := by
  intro n A p large band prime cut last lower upper
  by_cases early : smallScore p < mid
  · exact left large band prime cut last lower early
  · exact right large band prime cut last (Nat.le_of_not_gt early) upper

theorem QuoteBlock.of_slice {lo hi first size stage : ℕ} {pack : PackedState} {offer fees : ℕ}
    {fee : ℕ → ℕ} (start : 1 ≤ lo) (ordered : lo-1 ≤ hi) (height : 416 < hi) (last : hi ≤ 33536)
    (fits : referenceAddress (lo-1) first+size ≤ terminalHigh+1)
    (checkpoint : CheckpointSound stage pack) (chosen : stageLevel stage ≤ first)
    (room : 2*stageLevel stage+(hi-416) ≤ 2*hi)
    (checkedSlice : affineSlice pack (referenceAddress (lo-1) first) size (hi-(lo-1)) = some offer)
    (paid : checkAffineFees offer fees (hi-416) size = true)
    (prices : ∀ j, j < size → digit fees j ≤ fee (first+j)) :
    QuoteBlock lo hi first (first+size) fee := by
  intro n A p large band prime cut above lower upper
  let j := smallScore p-first
  have inside : j < size := by dsimp [j]; omega
  have score : first+j = smallScore p := Nat.add_sub_of_le lower
  have place : referenceAddress (lo-1) (smallScore p) = referenceAddress (lo-1) first+j := by
    unfold referenceAddress
    omega
  have state : (physicalPrefix stage pack).Sound n A (lo-1) :=
    checkpoint (initialHard_sound_shifted large start (by omega) band)
  have actual := affineSlice_sound inside checkedSlice
  have bound := checkAffineFees_sound inside paid
  have quote := actual_quote_of_offer (lo:=lo-1) (hi:=hi) (fee:=digit fees j)
    ordered height last prime cut above (chosen.trans lower) room (by omega) state (by
      rw [place]
      exact actual.trans_le bound)
  have cap := prices j inside
  rw [score] at cap
  exact quote.trans (by exact_mod_cast cap)

theorem QuoteBlock.of_word {lo hi first size stage : ℕ} {pack : PackedState} {offer fees word : ℕ}
    (start : 1 ≤ lo) (ordered : lo-1 ≤ hi) (height : 416 < hi) (last : hi ≤ 33536)
    (score : 1664 ≤ first) (fits : referenceAddress (lo-1) first+size ≤ terminalHigh+1)
    (checkpoint : CheckpointSound stage pack) (chosen : stageLevel stage ≤ first)
    (room : 2*stageLevel stage+(hi-416) ≤ 2*hi)
    (checkedSlice : affineSlice pack (referenceAddress (lo-1) first) size (hi-(lo-1)) = some offer)
    (paid : checkAffineFees offer fees (hi-416) size = true)
    (shared : affineWindow word (first-1664) size = fees) :
    QuoteBlock lo hi first (first+size) (fun k => digit word (k-1664)) :=
  QuoteBlock.of_slice (lo:=lo) (hi:=hi) (first:=first) (size:=size) (stage:=stage) (pack:=pack)
    (fee:=fun k => digit word (k-1664)) start ordered height last fits checkpoint chosen room checkedSlice paid (by
    intro j live
    rw [← shared, digit_affineWindow live, show first-1664+j = first+j-1664 by omega])

theorem score_cutoff {p : ℕ} (prime : p.Prime) (cut : 8192 ≤ p) : 1664 ≤ smallScore p := by
  have atEdge : edge 1664 = (8192:ℝ) := by
    norm_num [edge,show (1664:ℝ)/128=(13:ℕ) by norm_num, Real.rpow_natCast]
  by_contra! below
  have smaller := (BuchstabTwoCut.score_lt_edge prime).mp below
  norm_num only [Nat.cast_ofNat] at smaller
  rw [atEdge] at smaller
  exact smaller.not_ge (by exact_mod_cast cut)

theorem QuoteBlock.all_scores {lo hi n A p : ℕ} {fee : ℕ → ℕ}
    (block : QuoteBlock lo hi 1664 (hi-416) fee) (large : 511 ≤ n) (band : InFiniteScore lo hi n)
    (prime : p.Prime) (cut : 8192 ≤ p) (above : (p:ℝ) < edge (hi-416:ℕ)) :
    MarkQuote A n hi p (fee (smallScore p)) :=
  block large band prime cut above (score_cutoff prime cut) ((BuchstabTwoCut.score_lt_edge prime).mpr above)

#print axioms QuoteBlock.of_slice

end OppermannP2.HalfTerminalFive
