import OppermannP2.HalfTerminalQuadraticStock64PrefixPrincipal
import OppermannP2.HalfTerminalQuadraticStock64PrefixVariation
import OppermannP2.HalfTerminalQuadraticStock64PrefixDecreaseVerified

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open OrdinaryPackedRuns

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 0
set_option exponentiation.threshold 45000

private theorem exactCheck : decide (prefixInnerVariation 0 ≤ 4710813) = true :=
  lateStockEq% "Termwise archived variation, row 0"

private theorem sharedCheck : decide (prefixVariationCap 0 ≤ 4710813) = true :=
  lateStockEq% "18-slab archived variation, row 0"

theorem first_prefix_variation : prefixInnerVariation 0 ≤ 4710813 :=
  (prefix_variation_bound 0 (fun _ lo hi => prefixFee_adjacent 0 lo hi)).trans
    (of_decide_eq_true sharedCheck)

#print axioms first_prefix_variation

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
