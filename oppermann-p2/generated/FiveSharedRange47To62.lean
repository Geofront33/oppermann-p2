import FiveSharedRows47To50
import FiveSharedRows51To54
import FiveSharedRows55To58
import FiveSharedRows59To62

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

namespace FiveSharedRange47To62

theorem holdsAt {n : ℕ} (band : InFiniteScore 26736 26992 n) : HoldsAt n := by
  by_cases before0 : (n+1)^128≤2^26800
  · exact FiveSharedRows47To50.holdsAt (show InFiniteScore 26736 26800 n from ⟨band.1,before0⟩)
  by_cases before1 : (n+1)^128≤2^26864
  · exact FiveSharedRows51To54.holdsAt (show InFiniteScore 26800 26864 n from ⟨(lt_of_not_ge before0).le,before1⟩)
  by_cases before2 : (n+1)^128≤2^26928
  · exact FiveSharedRows55To58.holdsAt (show InFiniteScore 26864 26928 n from ⟨(lt_of_not_ge before1).le,before2⟩)
  exact FiveSharedRows59To62.holdsAt (show InFiniteScore 26928 26992 n from ⟨(lt_of_not_ge before2).le,band.2⟩)

#print axioms holdsAt

end FiveSharedRange47To62
