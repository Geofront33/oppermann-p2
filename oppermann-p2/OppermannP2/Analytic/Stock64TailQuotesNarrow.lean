import OppermannP2.HalfTerminalQuadraticStock64TailSources
import OppermannP2.HalfTerminalQuadraticStock64TailArchivedStages

/-! Stock64 tail quotes using the shared early prefix and only archived tail readouts afterwards. -/
namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open LegendreP2 LegendreP2.FiniteSieve
open Rebate800FeeData (commonTailCap)
open Rebate800Initial (ordinaryReplay)
open Rebate800Routes (Run)
open Rebate800Schedule (level recordedStage)
open Rebate800WideRows
open Rebate800WideRows.Stock64TailStages (lateArchive)
open StockTailAffine (Line rawOffer_translate)

set_option Elab.async false

private theorem read_of_tail_cap {n A lo hi k guard first last j : ℕ} {run : Run} {offer : Line}
    (stages : TailCoveredStages guard first last)
    (band : InFiniteScore lo hi n) (lower : 29504 ≤ lo) (fits : lo ≤ 33536)
    (upper : hi ≤ 31296) (room : 400 < hi) (side : A=n^2 ∨ A=n*(n+1))
    (used : run ∈ Rebate800OrdinaryTwoRoutes.runs)
    (firstStage : first ≤ run.bounds.stage) (lastStage : run.bounds.stage < last)
    (before : level (recordedStage run.bounds.stage) ≤ k)
    (start : run.bounds.lower ≤ j) (stop : j < run.bounds.upper)
    (sameAddress : offer.address = 10435+j+run.offset)
    (right : feeAddress lo k 0 ≤ offer.address) (readable : offer.address ≤ terminalHigh)
    (hardRead : (ordinaryReplay run.bounds.stage).hard.pos offer.address = offer.hard)
    (cap : commonTailCap guard j offer.hard - ((1+run.offset : ℕ) : ℤ)*offer.hard ≤ offer.mark) :
    WideRead n A lo hi k (offer.fee lo hi k) := by
  obtain ⟨words, physical, tails, hard⟩ := stages (wide_inputs lower band) fits band upper side
    run.bounds.stage firstStage lastStage
  have slope := (hard offer.address readable).trans hardRead
  have bound := tails run used rfl j start stop
  rw [← sameAddress, slope] at bound
  have marked := rawOffer_translate (newSpan := 0) bound slope
  simp only [rawOffer, Nat.cast_zero, zero_mul, add_zero, zero_sub, neg_mul] at marked
  exact offer.read room (Rebate800OrdinaryTwoRoutes.parameters used).1 before right readable physical
    slope ((le_sub_iff_add_le.mpr (by linarith only [marked])).trans cap)

private theorem read_from_tail_stages {n A : ℕ} {i : Fin 99} {k : ℕ}
    (stages : TailCoveredStages 25000 0 2337) (hard : TailHardReadouts)
    (band : InFiniteScore (rowAt i).lo (rowAt i).hi n) (side : A=n^2 ∨ A=n*(n+1))
    (late : tailStart ≤ k) (live : k < (rowAt i).hi-400) :
    WideRead n A (rowAt i).lo (rowAt i).hi k (tailFee i k) := by
  obtain ⟨lo, order, upper, span, _⟩ := rowAt_bounds i
  have leftLimit : ∀ a : Fin 99, (rowAt a).lo ≤ 31292 := by decide +kernel
  let q := feeAddress (rowAt i).lo k 0
  have left : 10950 ≤ q := by have := leftLimit i; dsimp [q, feeAddress, tailStart] at *; omega
  have right : q < 33188 := by dsimp [q, feeAddress]; omega
  obtain ⟨readable, seed | ⟨run, used, j, old⟩⟩ := tail_source left right
  · obtain ⟨_, slope, mark⟩ := seed
    rw [tailFee_live i live]
    exact StockTailAffine.read_of_seed band lo (by omega) (by omega)
      (by simp [tailLine]) readable slope mark
  · obtain ⟨nonseed, stage, first, last, same, cap⟩ := old
    have within := (Rebate800OrdinaryTwoRoutes.parameters used).1
    have score := Rebate800Schedule.level_bound ((Rebate800Schedule.recordedStage_le _).trans within)
    have slope := hard q left right nonseed
    rw [← stage] at slope
    rw [tailFee_live i live]
    exact read_of_tail_cap stages band lo (by omega) upper (by omega) side
      used (Nat.zero_le _) (Nat.lt_succ_of_le within)
      (score.trans (by dsimp [tailStart] at late; omega))
      first last same (by simp [tailLine]) readable slope cap

theorem tail_quotes_of_prefix_and_hard
    (early : WideCoveredStages 25000 0 1929 ∧
      WideAnchor 1928 Rebate800OrdinaryBoundary1928.packed)
    (hard : TailHardReadouts)
    (i : Fin 99) {n A p : ℕ}
    (inside : InFiniteScore (rowAt i).lo (rowAt i).hi n)
    (side : A=n^2 ∨ A=n*(n+1)) (prime : p.Prime) (rough : 5793 ≤ p)
    (last : (p:ℝ) < Cutpoints.edge ((rowAt i).hi-400:ℕ))
    (begins : tailStart ≤ smallScore p) (_ends : smallScore p < 31296) :
    (p:ℝ)*((Grid.Q:ℝ)/HalfJoint.width n)*HalfJoint.localFee n A p 5793 (2*(rowAt i).hi:ℕ)
      ((rowAt i).hi-400:ℕ)/((rowAt i).hi-400:ℕ) ≤ tailFee i (smallScore p) := by
  have stages : TailCoveredStages 25000 0 2337 :=
    TailCoveredStages.append (WideCoveredStages.tail early.1) (lateArchive early.2).1
  have live := (BuchstabTwoCut.score_lt_edge prime).mpr last
  obtain ⟨slot, offset, words, within, before, readable, state, offer⟩ :=
    read_from_tail_stages (i := i) (k := smallScore p) stages hard inside side begins live
  obtain ⟨lower, order, upper, _, _⟩ := rowAt_bounds i
  exact quote_of_readable lower order.le upper prime rough last within before readable state offer

#print axioms tail_quotes_of_prefix_and_hard

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
