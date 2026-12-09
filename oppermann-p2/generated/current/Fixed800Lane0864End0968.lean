import Fixed800Lane0864End0960

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane0864End0968

def state : State := ⟨⟨sharedWord% "Fixed800State0968-hard-up.bin", sharedWord% "Fixed800State0968-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State0968-mark-up.bin", sharedWord% "Fixed800State0968-mark-neg.bin"⟩,
  sharedWord% "Fixed800State0968-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 960 Fixed800Lane0864End0960.state 8 = some state :=
  packedCheck% "extended groups 960–968 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 864 Fixed800Anchor0864.state 104 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    864 96 8 Fixed800Anchor0864.state Fixed800Lane0864End0960.state state Fixed800Lane0864End0960.checked batch

end Fixed800Lane0864End0968
