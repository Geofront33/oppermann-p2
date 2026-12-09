import Fixed800Lane2528End2792

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane2528End2800

def state : State := ⟨⟨sharedWord% "Fixed800State2800-hard-up.bin", sharedWord% "Fixed800State2800-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State2800-mark-up.bin", sharedWord% "Fixed800State2800-mark-neg.bin"⟩,
  sharedWord% "Fixed800State2800-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 2792 Fixed800Lane2528End2792.state 8 = some state :=
  packedCheck% "extended groups 2792–2800 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 2528 Fixed800Anchor2528.state 272 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    2528 264 8 Fixed800Anchor2528.state Fixed800Lane2528End2792.state state Fixed800Lane2528End2792.checked batch

end Fixed800Lane2528End2800
