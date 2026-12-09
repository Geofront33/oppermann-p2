import Fixed800Lane0864End1008

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane0864End1016

def state : State := ⟨⟨sharedWord% "Fixed800State1016-hard-up.bin", sharedWord% "Fixed800State1016-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1016-mark-up.bin", sharedWord% "Fixed800State1016-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1016-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1008 Fixed800Lane0864End1008.state 8 = some state :=
  packedCheck% "extended groups 1008–1016 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 864 Fixed800Anchor0864.state 152 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    864 144 8 Fixed800Anchor0864.state Fixed800Lane0864End1008.state state Fixed800Lane0864End1008.checked batch

end Fixed800Lane0864End1016
