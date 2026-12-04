import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalPages0
import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalPages1
import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalPages2
import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalPages3
import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipalPages4

/-! Combine the checked score pages into the stock prefix principal certificate. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0

def principalBlocks : PrincipalBlock 0 prefixPrincipalCount :=
  principalPages0
    |>.append principalPages1
    |>.append principalPages2
    |>.append principalPages3
    |>.append principalPages4

theorem sharedPrincipalWeightSum_eq : prefixPrincipalWeightSum = 783819323892190746270315145698652819809125 := by
  rw [prefixPrincipalWeightSum_eq_replay]
  exact lateStockEq% "Prefix common principal weight"

#print axioms sharedPrincipalWeightSum_eq

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
