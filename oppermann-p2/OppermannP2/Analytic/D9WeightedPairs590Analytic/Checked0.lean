import OppermannP2.Analytic.D9WeightedPairs590Analytic.Data

namespace OppermannP2.D9Terminal.H590Analytic

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

theorem checked0 : ∀ t : Fin 16, checkedChoice (0+t.val) := by decide +kernel

#print axioms checked0

end OppermannP2.D9Terminal.H590Analytic
