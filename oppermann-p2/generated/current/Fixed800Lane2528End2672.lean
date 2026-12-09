import Fixed800Lane2528End2664

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane2528End2672

def state : State := ⟨⟨sharedWord% "Fixed800State2672-hard-up.bin", sharedWord% "Fixed800State2672-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State2672-mark-up.bin", sharedWord% "Fixed800State2672-mark-neg.bin"⟩,
  sharedWord% "Fixed800State2672-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 2664 Fixed800Lane2528End2664.state 8 = some state :=
  packedCheck% "extended groups 2664–2672 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 2528 Fixed800Anchor2528.state 144 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    2528 136 8 Fixed800Anchor2528.state Fixed800Lane2528End2664.state state Fixed800Lane2528End2664.checked batch

end Fixed800Lane2528End2672
