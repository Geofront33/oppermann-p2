import Fixed800Lane2248End2448

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane2248End2456

def state : State := ⟨⟨sharedWord% "Fixed800State2456-hard-up.bin", sharedWord% "Fixed800State2456-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State2456-mark-up.bin", sharedWord% "Fixed800State2456-mark-neg.bin"⟩,
  sharedWord% "Fixed800State2456-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 2448 Fixed800Lane2248End2448.state 8 = some state :=
  packedCheck% "extended groups 2448–2456 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 2248 Fixed800Anchor2248.state 208 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    2248 200 8 Fixed800Anchor2248.state Fixed800Lane2248End2448.state state Fixed800Lane2248End2448.checked batch

end Fixed800Lane2248End2456
