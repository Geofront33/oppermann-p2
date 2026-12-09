import Fixed800Lane2248End2440

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane2248End2448

def state : State := ⟨⟨sharedWord% "Fixed800State2448-hard-up.bin", sharedWord% "Fixed800State2448-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State2448-mark-up.bin", sharedWord% "Fixed800State2448-mark-neg.bin"⟩,
  sharedWord% "Fixed800State2448-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 2440 Fixed800Lane2248End2440.state 8 = some state :=
  packedCheck% "extended groups 2440–2448 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 2248 Fixed800Anchor2248.state 200 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    2248 192 8 Fixed800Anchor2248.state Fixed800Lane2248End2440.state state Fixed800Lane2248End2440.checked batch

end Fixed800Lane2248End2448
