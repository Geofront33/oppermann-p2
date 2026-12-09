import Fixed800Lane0864End0920

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane0864End0928

def state : State := ⟨⟨sharedWord% "Fixed800State0928-hard-up.bin", sharedWord% "Fixed800State0928-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State0928-mark-up.bin", sharedWord% "Fixed800State0928-mark-neg.bin"⟩,
  sharedWord% "Fixed800State0928-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 920 Fixed800Lane0864End0920.state 8 = some state :=
  packedCheck% "extended groups 920–928 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 864 Fixed800Anchor0864.state 64 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    864 56 8 Fixed800Anchor0864.state Fixed800Lane0864End0920.state state Fixed800Lane0864End0920.checked batch

end Fixed800Lane0864End0928
