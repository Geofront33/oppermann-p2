import OppermannP2.Analytic.AdaptivePackedCheckpoint
import OppermannP2.Analytic.AdaptivePackedWidePlan
import OppermannP2.Analytic.AdaptiveProfileSeeds

/-! Reuse the wide order plan for each ordinary slack. All fifteen replay
endpoints read the first and second marked columns from the same support table. -/

namespace OppermannP2.AdaptivePackedWideProfile

open Lean Elab Command
open AdaptivePackedWidePlan (mask)
open AdaptiveProfileSeeds (ordinary ordinaryCoefficients)
open AdaptivePackedStep (Output)
open AdaptivePackedAdvance (packSeed)
open HalfTable.Packed (Rows)

def input (k : ℕ) : Rows := (packSeed 833 (ordinary k)).getD (0,0)
def outputKind (_ : ℕ) : Output := .profile

elab "checkWideOrdinary% " k:num : command => do
  elabCommand (← `(checkAdaptivePacked% 833, 190, 8,
    (mask 833), ordinaryCoefficients, outputKind, (input $k)))

set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option exponentiation.threshold 10000000

namespace Slack01
checkWideOrdinary% 1
end Slack01

namespace Slack02
checkWideOrdinary% 2
end Slack02

namespace Slack03
checkWideOrdinary% 3
end Slack03

namespace Slack04
checkWideOrdinary% 4
end Slack04

namespace Slack05
checkWideOrdinary% 5
end Slack05

namespace Slack06
checkWideOrdinary% 6
end Slack06

namespace Slack07
checkWideOrdinary% 7
end Slack07

namespace Slack08
checkWideOrdinary% 8
end Slack08

namespace Slack09
checkWideOrdinary% 9
end Slack09

namespace Slack10
checkWideOrdinary% 10
end Slack10

namespace Slack11
checkWideOrdinary% 11
end Slack11

namespace Slack12
checkWideOrdinary% 12
end Slack12

namespace Slack13
checkWideOrdinary% 13
end Slack13

namespace Slack14
checkWideOrdinary% 14
end Slack14

namespace Slack15
checkWideOrdinary% 15
end Slack15

end OppermannP2.AdaptivePackedWideProfile
