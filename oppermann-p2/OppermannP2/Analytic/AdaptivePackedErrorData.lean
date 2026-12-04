import OppermannP2.Analytic.AdaptivePackedCheckpoint
import OppermannP2.Analytic.AdaptivePackedPlan

/-! Directed harmonic error for the first adaptive D9 marked column
at score 190 and level 828. -/

namespace OppermannP2.AdaptivePackedFirstError

open AdaptivePackedPlan (mask)
open AdaptivePackedStep (Output)
open HalfTable.Packed (Rows)
open LegendreP2.DyadicRosserSchedule (packet)

def coefficient (v : ℕ) : ℕ → ℕ := (packet v).ell
def outputKind (v : ℕ) : Output := .error (packet v).rho (packet v).fail
def seed : Rows := (0,0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
set_option exponentiation.threshold 10000000 in
checkAdaptivePacked% 829, 190, 8, (mask 829), coefficient, outputKind, seed

end OppermannP2.AdaptivePackedFirstError
