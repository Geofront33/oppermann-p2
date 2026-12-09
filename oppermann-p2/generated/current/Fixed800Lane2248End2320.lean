import Fixed800Lane2248End2312

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane2248End2320

def state : State := ⟨⟨sharedWord% "Fixed800State2320-hard-up.bin", sharedWord% "Fixed800State2320-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State2320-mark-up.bin", sharedWord% "Fixed800State2320-mark-neg.bin"⟩,
  sharedWord% "Fixed800State2320-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 2312 Fixed800Lane2248End2312.state 8 = some state :=
  packedCheck% "extended groups 2312–2320 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 2248 Fixed800Anchor2248.state 72 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    2248 64 8 Fixed800Anchor2248.state Fixed800Lane2248End2312.state state Fixed800Lane2248End2312.checked batch

end Fixed800Lane2248End2320
