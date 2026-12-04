import OppermannP2.InitialLastWindowExtension
import OppermannP2.Analytic.SchoenfeldGreavesNoPsi

/-! Continuous initial coverage with all prime estimates discharged. -/

namespace OppermannP2

theorem initial_verified {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 2^55-1) : HoldsAt n := by
  by_cases small : n ≤ 549756376928
  · exact InitialCertificate.through549756376928 lo small
  exact HalfGreaves.initial_bridge_verified (by omega) hi

#print axioms initial_verified

end OppermannP2
