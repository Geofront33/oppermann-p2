import FiveSharedRows81To86Rows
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

namespace FiveSharedRows81To86

open private large from OppermannP2.HalfTerminalFiveHorizonVerified

theorem holdsAt {n : ℕ} (band : InFiniteScore 27280 27376 n) : HoldsAt n := by
  by_cases before81 : (n+1)^128≤2^27296
  · have inside : InFiniteScore 27280 27296 n := ⟨band.1, before81⟩
    exact Row81.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=81) (by decide) inside) (by decide) inside)
  by_cases before82 : (n+1)^128≤2^27312
  · have inside : InFiniteScore 27296 27312 n := ⟨(lt_of_not_ge before81).le, before82⟩
    exact Row82.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=82) (by decide) inside) (by decide) inside)
  by_cases before83 : (n+1)^128≤2^27328
  · have inside : InFiniteScore 27312 27328 n := ⟨(lt_of_not_ge before82).le, before83⟩
    exact Row83.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=83) (by decide) inside) (by decide) inside)
  by_cases before84 : (n+1)^128≤2^27344
  · have inside : InFiniteScore 27328 27344 n := ⟨(lt_of_not_ge before83).le, before84⟩
    exact Row84.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=84) (by decide) inside) (by decide) inside)
  by_cases before85 : (n+1)^128≤2^27360
  · have inside : InFiniteScore 27344 27360 n := ⟨(lt_of_not_ge before84).le, before85⟩
    exact Row85.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=85) (by decide) inside) (by decide) inside)
  have inside : InFiniteScore 27360 27376 n := ⟨(lt_of_not_ge before85).le, band.2⟩
  exact Row86.holds inside (fun _ _ => FiveArchiveThrough2428.observed
    (large (i:=86) (by decide) inside) (by decide) inside)

#print axioms holdsAt

end FiveSharedRows81To86

/- Middle receipt SHA-256 d46cec385d6731b7d66c0530d359750122c23b05d4397e2ca538d5cccfc60e73
   Head receipt SHA-256 374b47c78afbaf517fcefc616d339a8b3c5cde7f7d905bcfa90867225f8d5285 -/
