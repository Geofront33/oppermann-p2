import Fixed800Lane2248End2504

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane2248End2512

def state : State := ⟨⟨sharedWord% "Fixed800State2512-hard-up.bin", sharedWord% "Fixed800State2512-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State2512-mark-up.bin", sharedWord% "Fixed800State2512-mark-neg.bin"⟩,
  sharedWord% "Fixed800State2512-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 2504 Fixed800Lane2248End2504.state 8 = some state :=
  packedCheck% "extended groups 2504–2512 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 2248 Fixed800Anchor2248.state 264 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    2248 256 8 Fixed800Anchor2248.state Fixed800Lane2248End2504.state state Fixed800Lane2248End2504.checked batch

end Fixed800Lane2248End2512
