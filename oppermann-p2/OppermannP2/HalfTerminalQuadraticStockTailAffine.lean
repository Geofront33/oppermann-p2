import OppermannP2.HalfTerminalQuadraticRebate800WideStages
import OppermannP2.HalfTerminalQuadraticRebate800WideGeometry

/-! An existing tail observation at one physical address gives an affine
upper bound for any row querying that address with a different span. -/

namespace OppermannP2.HalfTerminalQuadratic.StockTailAffine

open LegendreP2.Elementary (up)
open Rebate800FeeData (commonTailCap)
open Rebate800Initial (initial ordinaryReplay stage0_sound)
open Rebate800Routes (Run)
open Rebate800Schedule (count State level recordedStage)
open Rebate800WideRows (WideCoveredStages WideRead wide_inputs)
open private le_up_mul from LegendreP2.Elementary

set_option Elab.async false

structure Line where
  address : ℕ
  hard : ℤ
  mark : ℤ

/-- The intercept is relative to the unshifted physical query address. -/
def Line.intercept (offer : Line) (query : ℕ) : ℤ :=
  offer.mark + ((offer.address : ℤ)-query)*offer.hard

def Line.raw (offer : Line) (query span : ℕ) : ℤ :=
  offer.intercept query + (span : ℤ)*offer.hard

def Line.fee (offer : Line) (lo hi k : ℕ) : ℕ :=
  up (offer.raw (feeAddress lo k 0) (hi-lo)).toNat (hi-400)

theorem rawOffer_translate {words : TerminalWords} {address oldSpan newSpan : ℕ} {cap hard : ℤ}
    (old : rawOffer words address oldSpan ≤ cap)
    (slope : words.hard.pos address = hard) :
    rawOffer words address newSpan ≤ cap + ((newSpan : ℤ)-oldSpan)*hard := by
  simp only [rawOffer,slope] at old ⊢
  calc
    _ = words.marks 0 address true + (oldSpan : ℤ)*hard +
        ((newSpan : ℤ)-oldSpan)*hard := by ring
    _ ≤ _ := add_le_add_left old _

theorem Line.raw_offer_le {offer : Line} {words : TerminalWords} {query span : ℕ}
    (right : query ≤ offer.address)
    (slope : words.hard.pos offer.address = offer.hard)
    (marks : words.marks 0 offer.address true ≤ offer.mark) :
    rawOffer words offer.address (span+(offer.address-query)) ≤ offer.raw query span := by
  simp only [rawOffer,Line.raw,Line.intercept,slope,Nat.cast_add,Nat.cast_sub right]
  convert add_le_add_left marks (((span : ℤ)+((offer.address : ℤ)-query))*offer.hard) using 1; ring

theorem Line.read {offer : Line} {words : TerminalWords} {n A lo hi k slot : ℕ}
    (room : 400 < hi) (live : slot ≤ count) (before : level (recordedStage slot) ≤ k)
    (right : feeAddress lo k 0 ≤ offer.address) (readable : offer.address ≤ terminalHigh)
    (physical : State n A lo slot words)
    (slope : words.hard.pos offer.address = offer.hard)
    (marks : words.marks 0 offer.address true ≤ offer.mark) :
    WideRead n A lo hi k (offer.fee lo hi k) := by
  let offset := offer.address-feeAddress lo k 0
  have address : feeAddress lo k offset = offer.address := by
    unfold offset feeAddress at *
    omega
  refine ⟨slot,offset,words,live,before,address ▸ readable,physical,?_⟩
  rw [address]
  apply (offer.raw_offer_le right slope marks).trans
  have nonneg : offer.raw (feeAddress lo k 0) (hi-lo) ≤
      ((offer.raw (feeAddress lo k 0) (hi-lo)).toNat : ℤ) := by omega
  apply nonneg.trans
  unfold Line.fee
  rw [Nat.mul_comm (hi-400)]
  exact_mod_cast le_up_mul _ _ (show 0 < hi-400 by omega)

theorem read_of_stock_cap {n A lo hi k guard first last j : ℕ} {run : Run} {offer : Line}
    (stages : WideCoveredStages guard first last)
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
  obtain ⟨words,physical,observed⟩ := stages (wide_inputs lower band) fits band upper side
    run.bounds.stage firstStage lastStage
  have slope := (observed.hard offer.address readable).trans hardRead
  have bound := observed.tail run used rfl j start stop
  rw [← sameAddress,slope] at bound
  have marked := rawOffer_translate (newSpan:=0) bound slope
  simp only [rawOffer,Nat.cast_zero,zero_mul,add_zero,zero_sub,neg_mul] at marked
  exact offer.read room (Rebate800OrdinaryTwoRoutes.parameters used).1 before right readable physical
    slope ((le_sub_iff_add_le.mpr (by linarith only [marked])).trans cap)

theorem read_of_seed {n A lo hi k : ℕ} {offer : Line}
    (band : InFiniteScore lo hi n) (lower : 29504 ≤ lo) (fits : lo ≤ 33536) (room : 400 < hi)
    (right : feeAddress lo k 0 ≤ offer.address) (readable : offer.address ≤ terminalHigh)
    (hardRead : initial.hard.pos offer.address = offer.hard)
    (markRead : initial.marks 0 offer.address true ≤ offer.mark) :
    WideRead n A lo hi k (offer.fee lo hi k) := by
  have zero : recordedStage 0 = 0 := Nat.eq_zero_of_le_zero (Rebate800Schedule.recordedStage_le 0)
  have before : level (recordedStage 0) ≤ k := by rw [zero]; exact Nat.zero_le k
  exact offer.read room (Nat.zero_le count) before right readable
    (stage0_sound (wide_inputs lower band) fits band) hardRead markRead

#print axioms rawOffer_translate
#print axioms Line.read
#print axioms read_of_stock_cap
#print axioms read_of_seed

end OppermannP2.HalfTerminalQuadratic.StockTailAffine
