import FiveSharedRows55To58Rows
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

namespace FiveSharedRows55To58

open private large from OppermannP2.HalfTerminalFiveHorizonVerified

theorem holdsAt {n : ℕ} (band : InFiniteScore 26864 26928 n) : HoldsAt n := by
  by_cases before55 : (n+1)^128≤2^26880
  · have inside : InFiniteScore 26864 26880 n := ⟨band.1, before55⟩
    exact Row55.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=55) (by decide) inside) (by decide) inside)
  by_cases before56 : (n+1)^128≤2^26896
  · have inside : InFiniteScore 26880 26896 n := ⟨(lt_of_not_ge before55).le, before56⟩
    exact Row56.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=56) (by decide) inside) (by decide) inside)
  by_cases before57 : (n+1)^128≤2^26912
  · have inside : InFiniteScore 26896 26912 n := ⟨(lt_of_not_ge before56).le, before57⟩
    exact Row57.holds inside (fun _ _ => FiveArchiveThrough2428.observed
      (large (i:=57) (by decide) inside) (by decide) inside)
  have inside : InFiniteScore 26912 26928 n := ⟨(lt_of_not_ge before57).le, band.2⟩
  exact Row58.holds inside (fun _ _ => FiveArchiveThrough2428.observed
    (large (i:=58) (by decide) inside) (by decide) inside)

#print axioms holdsAt

end FiveSharedRows55To58

/- Middle receipt SHA-256 7c3611614fcda9cbab2c0236e1e4b4d373f10cede7afb65c347a5cae6734cfc3
   Head receipt SHA-256 680104c305c25754bd7deab96877335df61895ec2b61c53c44426dcc980266a3 -/
