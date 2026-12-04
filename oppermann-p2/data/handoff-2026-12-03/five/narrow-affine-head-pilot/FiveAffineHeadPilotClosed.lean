import FiveAffineHeadPilotAllRows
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

namespace FiveSharedRows146To441

open private large from OppermannP2.HalfTerminalFiveHorizonVerified

theorem affineHoldsAtThrough151 {n : ℕ} (band : InFiniteScore 28320 28344 n) : HoldsAt n := by
  by_cases before146 : (n+1)^128≤2^28324
  · have inside : InFiniteScore 28320 28324 n := ⟨band.1, before146⟩
    exact PilotRow146.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=146) (by decide) inside) (by decide) inside)
  by_cases before147 : (n+1)^128≤2^28328
  · have inside : InFiniteScore 28324 28328 n := ⟨(lt_of_not_ge before146).le, before147⟩
    exact PilotRow147.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=147) (by decide) inside) (by decide) inside)
  by_cases before148 : (n+1)^128≤2^28332
  · have inside : InFiniteScore 28328 28332 n := ⟨(lt_of_not_ge before147).le, before148⟩
    exact PilotRow148.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=148) (by decide) inside) (by decide) inside)
  by_cases before149 : (n+1)^128≤2^28336
  · have inside : InFiniteScore 28332 28336 n := ⟨(lt_of_not_ge before148).le, before149⟩
    exact PilotRow149.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=149) (by decide) inside) (by decide) inside)
  by_cases before150 : (n+1)^128≤2^28340
  · have inside : InFiniteScore 28336 28340 n := ⟨(lt_of_not_ge before149).le, before150⟩
    exact PilotRow150.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=150) (by decide) inside) (by decide) inside)
  have inside : InFiniteScore 28340 28344 n := ⟨(lt_of_not_ge before150).le, band.2⟩
  exact PilotRow151.holds inside (fun _ _ => FiveArchiveThrough2428.observed
    (large (i:=151) (by decide) inside) (by decide) inside)

#print axioms affineHoldsAtThrough151

end FiveSharedRows146To441
