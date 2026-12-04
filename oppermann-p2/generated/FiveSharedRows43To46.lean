import FiveSharedRows43To46Rows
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

namespace FiveSharedRows43To46

open private large from OppermannP2.HalfTerminalFiveHorizonVerified

theorem holdsAt {n : ℕ} (band : InFiniteScore 26672 26736 n) : HoldsAt n := by
  by_cases before43 : (n+1)^128≤2^26688
  · have inside : InFiniteScore 26672 26688 n := ⟨band.1, before43⟩
    exact Row43.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=43) (by decide) inside) (by decide) inside)
  by_cases before44 : (n+1)^128≤2^26704
  · have inside : InFiniteScore 26688 26704 n := ⟨(lt_of_not_ge before43).le, before44⟩
    exact Row44.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=44) (by decide) inside) (by decide) inside)
  by_cases before45 : (n+1)^128≤2^26720
  · have inside : InFiniteScore 26704 26720 n := ⟨(lt_of_not_ge before44).le, before45⟩
    exact Row45.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=45) (by decide) inside) (by decide) inside)
  have inside : InFiniteScore 26720 26736 n := ⟨(lt_of_not_ge before45).le, band.2⟩
  exact Row46.holds inside (fun _ _ => FiveArchiveThrough2428.observed
    (large (i:=46) (by decide) inside) (by decide) inside)

#print axioms holdsAt

end FiveSharedRows43To46
