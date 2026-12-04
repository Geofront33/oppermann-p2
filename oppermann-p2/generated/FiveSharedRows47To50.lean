import FiveSharedRows47To50Rows
import OppermannP2.HalfTerminalFiveHorizonVerified
import FiveArchiveThrough2428

open OppermannP2 OppermannP2.HalfTerminalFive
open OppermannP2.HalfTerminalFive.SharedBatch
open Finset
open LegendreP2.Elementary (up)
open HalfTerminalQuadratic (centeredFee lowWord lowWordFromBank lowWord_eq_bank middleWord)
open private receiptWord from OppermannP2.HalfTerminalFiveMomentBudget

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveSharedRows47To50

open private large from OppermannP2.HalfTerminalFiveHorizonVerified

theorem holdsAt {n : ℕ} (band : InFiniteScore 26736 26800 n) : HoldsAt n := by
  by_cases before47 : (n+1)^128≤2^26752
  · have inside : InFiniteScore 26736 26752 n := ⟨band.1, before47⟩
    exact Row47.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=47) (by decide) inside) (by decide) inside)
  by_cases before48 : (n+1)^128≤2^26768
  · have inside : InFiniteScore 26752 26768 n := ⟨(lt_of_not_ge before47).le, before48⟩
    exact Row48.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=48) (by decide) inside) (by decide) inside)
  by_cases before49 : (n+1)^128≤2^26784
  · have inside : InFiniteScore 26768 26784 n := ⟨(lt_of_not_ge before48).le, before49⟩
    exact Row49.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=49) (by decide) inside) (by decide) inside)
  have inside : InFiniteScore 26784 26800 n := ⟨(lt_of_not_ge before49).le, band.2⟩
  exact Row50.holds inside (fun _ _ => FiveArchiveThrough2428.observed
    (large (i:=50) (by decide) inside) (by decide) inside)

#print axioms holdsAt

end FiveSharedRows47To50

/- Middle receipt SHA-256 42c7cceac2768d7347b2402a0e36772604e99e20e23d71882df3bb94db508ee5
   Head receipt SHA-256 761ac3da846259f4dff2a7c925e045e6ab15e71c46917f1f017ac3c5e5d348c7 -/
