import FiveSharedRows51To54Rows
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

namespace FiveSharedRows51To54

open private large from OppermannP2.HalfTerminalFiveHorizonVerified

theorem holdsAt {n : ℕ} (band : InFiniteScore 26800 26864 n) : HoldsAt n := by
  by_cases before51 : (n+1)^128≤2^26816
  · have inside : InFiniteScore 26800 26816 n := ⟨band.1, before51⟩
    exact Row51.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=51) (by decide) inside) (by decide) inside)
  by_cases before52 : (n+1)^128≤2^26832
  · have inside : InFiniteScore 26816 26832 n := ⟨(lt_of_not_ge before51).le, before52⟩
    exact Row52.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=52) (by decide) inside) (by decide) inside)
  by_cases before53 : (n+1)^128≤2^26848
  · have inside : InFiniteScore 26832 26848 n := ⟨(lt_of_not_ge before52).le, before53⟩
    exact Row53.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=53) (by decide) inside) (by decide) inside)
  have inside : InFiniteScore 26848 26864 n := ⟨(lt_of_not_ge before53).le, band.2⟩
  exact Row54.holds inside (fun _ _ => FiveArchiveThrough2428.observed
    (large (i:=54) (by decide) inside) (by decide) inside)

#print axioms holdsAt

end FiveSharedRows51To54

/- Middle receipt SHA-256 d31798d575cd5938db8a6545a54e5a194093b52efa678ff16ae319eea8c3c9b0
   Head receipt SHA-256 ea3825af59e9d95228ca1851be92befa1f9d1027e8f9c2d8259b7ab5d48d1694 -/
