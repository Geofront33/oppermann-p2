import FiveSharedRows75To80Rows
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

namespace FiveSharedRows75To80

open private large from OppermannP2.HalfTerminalFiveHorizonVerified

theorem holdsAt {n : ℕ} (band : InFiniteScore 27184 27280 n) : HoldsAt n := by
  by_cases before75 : (n+1)^128≤2^27200
  · have inside : InFiniteScore 27184 27200 n := ⟨band.1, before75⟩
    exact Row75.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=75) (by decide) inside) (by decide) inside)
  by_cases before76 : (n+1)^128≤2^27216
  · have inside : InFiniteScore 27200 27216 n := ⟨(lt_of_not_ge before75).le, before76⟩
    exact Row76.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=76) (by decide) inside) (by decide) inside)
  by_cases before77 : (n+1)^128≤2^27232
  · have inside : InFiniteScore 27216 27232 n := ⟨(lt_of_not_ge before76).le, before77⟩
    exact Row77.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=77) (by decide) inside) (by decide) inside)
  by_cases before78 : (n+1)^128≤2^27248
  · have inside : InFiniteScore 27232 27248 n := ⟨(lt_of_not_ge before77).le, before78⟩
    exact Row78.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=78) (by decide) inside) (by decide) inside)
  by_cases before79 : (n+1)^128≤2^27264
  · have inside : InFiniteScore 27248 27264 n := ⟨(lt_of_not_ge before78).le, before79⟩
    exact Row79.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=79) (by decide) inside) (by decide) inside)
  have inside : InFiniteScore 27264 27280 n := ⟨(lt_of_not_ge before79).le, band.2⟩
  exact Row80.holds inside (fun _ _ => FiveArchiveThrough2428.observed
    (large (i:=80) (by decide) inside) (by decide) inside)

#print axioms holdsAt

end FiveSharedRows75To80

/- Middle receipt SHA-256 0d8d42fde27d88be514d4983df8dd07909beed496172d37b5b4bbd31cc0d3c2c
   Head receipt SHA-256 433decc610e748b096b5b9e2e8d6b99fad2b8dc1911d09f14c8790eb708d4637 -/
