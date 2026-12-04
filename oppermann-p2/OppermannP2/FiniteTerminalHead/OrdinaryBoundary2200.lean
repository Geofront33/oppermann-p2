import OppermannP2.HalfTerminalQuadraticOrdinaryPackedScan

namespace OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryBoundary2200

open LegendreP2.Joint.Packed (biasWord)
open OrdinaryPackedRuns

set_option Elab.async false

noncomputable section

local macro "endWord%" column:num : term => `(ordinaryRebateEndpoint% 2200 $column)

private def endMarks : FourPairs := ⟨⟨endWord% 0,endWord% 1⟩,⟨endWord% 2,endWord% 3⟩,⟨endWord% 4,endWord% 5⟩,⟨endWord% 6,endWord% 7⟩⟩
def packed : PackedState := ⟨⟨endWord% 8 - biasWord 34176,endWord% 9 - biasWord 34176⟩,endMarks.word⟩

end
end OppermannP2.HalfTerminalQuadratic.Rebate800OrdinaryBoundary2200
