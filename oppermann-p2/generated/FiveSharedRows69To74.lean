import FiveSharedRows69To74Rows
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

namespace FiveSharedRows69To74

open private large from OppermannP2.HalfTerminalFiveHorizonVerified

theorem holdsAt {n : ℕ} (band : InFiniteScore 27088 27184 n) : HoldsAt n := by
  by_cases before69 : (n+1)^128≤2^27104
  · have inside : InFiniteScore 27088 27104 n := ⟨band.1, before69⟩
    exact Row69.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=69) (by decide) inside) (by decide) inside)
  by_cases before70 : (n+1)^128≤2^27120
  · have inside : InFiniteScore 27104 27120 n := ⟨(lt_of_not_ge before69).le, before70⟩
    exact Row70.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=70) (by decide) inside) (by decide) inside)
  by_cases before71 : (n+1)^128≤2^27136
  · have inside : InFiniteScore 27120 27136 n := ⟨(lt_of_not_ge before70).le, before71⟩
    exact Row71.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=71) (by decide) inside) (by decide) inside)
  by_cases before72 : (n+1)^128≤2^27152
  · have inside : InFiniteScore 27136 27152 n := ⟨(lt_of_not_ge before71).le, before72⟩
    exact Row72.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=72) (by decide) inside) (by decide) inside)
  by_cases before73 : (n+1)^128≤2^27168
  · have inside : InFiniteScore 27152 27168 n := ⟨(lt_of_not_ge before72).le, before73⟩
    exact Row73.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=73) (by decide) inside) (by decide) inside)
  have inside : InFiniteScore 27168 27184 n := ⟨(lt_of_not_ge before73).le, band.2⟩
  exact Row74.holds inside (fun _ _ => FiveArchiveThrough2428.observed
    (large (i:=74) (by decide) inside) (by decide) inside)

#print axioms holdsAt

end FiveSharedRows69To74

/- Middle receipt SHA-256 fd978c5c093c75dd9b1dd918ddf9be3786a6eef5cf2d4f913944b33bd86bdf58
   Head receipt SHA-256 41341a988174e79d22b0cc47db36480b90dbf16df6668bd3c6860bbd72b71e6e -/
