import FiveSharedRows59To62Rows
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

namespace FiveSharedRows59To62

open private large from OppermannP2.HalfTerminalFiveHorizonVerified

theorem holdsAt {n : ℕ} (band : InFiniteScore 26928 26992 n) : HoldsAt n := by
  by_cases before59 : (n+1)^128≤2^26944
  · have inside : InFiniteScore 26928 26944 n := ⟨band.1, before59⟩
    exact Row59.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=59) (by decide) inside) (by decide) inside)
  by_cases before60 : (n+1)^128≤2^26960
  · have inside : InFiniteScore 26944 26960 n := ⟨(lt_of_not_ge before59).le, before60⟩
    exact Row60.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=60) (by decide) inside) (by decide) inside)
  by_cases before61 : (n+1)^128≤2^26976
  · have inside : InFiniteScore 26960 26976 n := ⟨(lt_of_not_ge before60).le, before61⟩
    exact Row61.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=61) (by decide) inside) (by decide) inside)
  have inside : InFiniteScore 26976 26992 n := ⟨(lt_of_not_ge before61).le, band.2⟩
  exact Row62.holds inside (fun _ _ => FiveArchiveThrough2428.observed
    (large (i:=62) (by decide) inside) (by decide) inside)

#print axioms holdsAt

end FiveSharedRows59To62

/- Middle receipt SHA-256 9204b61d6fbd1651cd38447647b426fb1995f8bc7b6ced393314dc843208a1fb
   Head receipt SHA-256 fd7b85b1533dbb7191fe25d1edfc493fb9713f2f7dbf27a3d650b707014c5847 -/
