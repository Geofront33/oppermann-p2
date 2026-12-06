import OppermannP2.Analytic.D8Pilot1968Budget

/-! Exact rebates at the four scores of the first grouped D8 pilot. -/

namespace OppermannP2.D8Pilot1968

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 10000000

theorem numeric : ∀ k : Fin 4, 4*(pilotCredit k:ℤ)*trim k ≤ wordRefund k := by
  intro k
  fin_cases k <;> decide +kernel

#print axioms numeric

end OppermannP2.D8Pilot1968
