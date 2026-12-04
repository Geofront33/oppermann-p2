import FiveSharedRows63To68
import FiveSharedRows69To74
import FiveSharedRows75To80
import FiveSharedRows81To86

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

namespace FiveSharedRange63To86

theorem holdsAt {n : ℕ} (band : InFiniteScore 26992 27376 n) : HoldsAt n := by
  by_cases before0 : (n+1)^128≤2^27088
  · exact FiveSharedRows63To68.holdsAt (show InFiniteScore 26992 27088 n from ⟨band.1,before0⟩)
  by_cases before1 : (n+1)^128≤2^27184
  · exact FiveSharedRows69To74.holdsAt (show InFiniteScore 27088 27184 n from ⟨(lt_of_not_ge before0).le,before1⟩)
  by_cases before2 : (n+1)^128≤2^27280
  · exact FiveSharedRows75To80.holdsAt (show InFiniteScore 27184 27280 n from ⟨(lt_of_not_ge before1).le,before2⟩)
  exact FiveSharedRows81To86.holdsAt (show InFiniteScore 27280 27376 n from ⟨(lt_of_not_ge before2).le,band.2⟩)

#print axioms holdsAt

end FiveSharedRange63To86
