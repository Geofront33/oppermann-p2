import FiveSharedRows63To68Rows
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

namespace FiveSharedRows63To68

open private large from OppermannP2.HalfTerminalFiveHorizonVerified

theorem holdsAt {n : ℕ} (band : InFiniteScore 26992 27088 n) : HoldsAt n := by
  by_cases before63 : (n+1)^128≤2^27008
  · have inside : InFiniteScore 26992 27008 n := ⟨band.1, before63⟩
    exact Row63.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=63) (by decide) inside) (by decide) inside)
  by_cases before64 : (n+1)^128≤2^27024
  · have inside : InFiniteScore 27008 27024 n := ⟨(lt_of_not_ge before63).le, before64⟩
    exact Row64.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=64) (by decide) inside) (by decide) inside)
  by_cases before65 : (n+1)^128≤2^27040
  · have inside : InFiniteScore 27024 27040 n := ⟨(lt_of_not_ge before64).le, before65⟩
    exact Row65.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=65) (by decide) inside) (by decide) inside)
  by_cases before66 : (n+1)^128≤2^27056
  · have inside : InFiniteScore 27040 27056 n := ⟨(lt_of_not_ge before65).le, before66⟩
    exact Row66.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=66) (by decide) inside) (by decide) inside)
  by_cases before67 : (n+1)^128≤2^27072
  · have inside : InFiniteScore 27056 27072 n := ⟨(lt_of_not_ge before66).le, before67⟩
    exact Row67.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=67) (by decide) inside) (by decide) inside)
  have inside : InFiniteScore 27072 27088 n := ⟨(lt_of_not_ge before67).le, band.2⟩
  exact Row68.holds inside (fun _ _ => FiveArchiveThrough2428.observed
    (large (i:=68) (by decide) inside) (by decide) inside)

#print axioms holdsAt

end FiveSharedRows63To68

/- Middle receipt SHA-256 ee180cffde08bcd8dd2364e332cd5a64270f421dca057288661b4e5e9ae94a83
   Head receipt SHA-256 0dfe95a715145ff1c0a56e187d2bef7320d82f6a4c900033775563cfcea80866 -/
