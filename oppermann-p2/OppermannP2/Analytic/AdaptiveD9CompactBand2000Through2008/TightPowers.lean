import OppermannP2.Analytic.AdaptiveD9BandRounding
import OppermannP2.Analytic.BrunPowerRegistryCompact2000Through2008

/-! Check the least upper values for the one shared exponent bank. -/

namespace OppermannP2.BrunBudget.RegistryCompact2000Through2008

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

theorem checked_tight : checkTightPowerRegistry entries=true := by decide +kernel

#print axioms checked_tight

end OppermannP2.BrunBudget.RegistryCompact2000Through2008
