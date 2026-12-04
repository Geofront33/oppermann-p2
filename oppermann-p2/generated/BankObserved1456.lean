import Through1456
import OppermannP2.HalfTerminalFiveSharedLimitCheck
import OppermannP2.HalfTerminalFiveLimitArchive

open OppermannP2.HalfTerminalFive
open FivePackedReplay.Through1456

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace BankObserved1456

theorem first : LimitArchive.limits 1454=caps1454 := fiveLimitAgreement% caps1454

theorem second : LimitArchive.limits 1455=caps1455 := fiveLimitAgreement% caps1455

attribute [local irreducible] LimitArchive.limits

theorem agreement (i : ℕ) (lower : 1454 ≤ i) (upper : i < 1456) :
    observe i=(LimitArchive.limits i).check := by
  have choice : i=1454 ∨ i=1455 := by omega
  rcases choice with rfl|rfl
  · exact congrArg Limits.check first.symm
  · exact congrArg Limits.check second.symm

#print axioms first
#print axioms second
#print axioms agreement

end BankObserved1456
