import Fixed800Lane0864End0976

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane0864End0984

def state : State := ⟨⟨sharedWord% "Fixed800State0984-hard-up.bin", sharedWord% "Fixed800State0984-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State0984-mark-up.bin", sharedWord% "Fixed800State0984-mark-neg.bin"⟩,
  sharedWord% "Fixed800State0984-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 976 Fixed800Lane0864End0976.state 8 = some state :=
  packedCheck% "extended groups 976–984 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 864 Fixed800Anchor0864.state 120 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    864 112 8 Fixed800Anchor0864.state Fixed800Lane0864End0976.state state Fixed800Lane0864End0976.checked batch

end Fixed800Lane0864End0984
