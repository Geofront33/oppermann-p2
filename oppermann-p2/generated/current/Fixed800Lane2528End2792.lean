import Fixed800Lane2528End2784

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane2528End2792

def state : State := ⟨⟨sharedWord% "Fixed800State2792-hard-up.bin", sharedWord% "Fixed800State2792-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State2792-mark-up.bin", sharedWord% "Fixed800State2792-mark-neg.bin"⟩,
  sharedWord% "Fixed800State2792-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 2784 Fixed800Lane2528End2784.state 8 = some state :=
  packedCheck% "extended groups 2784–2792 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 2528 Fixed800Anchor2528.state 264 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    2528 256 8 Fixed800Anchor2528.state Fixed800Lane2528End2784.state state Fixed800Lane2528End2784.checked batch

end Fixed800Lane2528End2792
