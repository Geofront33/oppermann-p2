import Fixed800Lane1416End1568

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1416End1576

def state : State := ⟨⟨sharedWord% "Fixed800State1576-hard-up.bin", sharedWord% "Fixed800State1576-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1576-mark-up.bin", sharedWord% "Fixed800State1576-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1576-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1568 Fixed800Lane1416End1568.state 8 = some state :=
  packedCheck% "extended groups 1568–1576 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1416 Fixed800Anchor1416.state 160 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1416 152 8 Fixed800Anchor1416.state Fixed800Lane1416End1568.state state Fixed800Lane1416End1568.checked batch

end Fixed800Lane1416End1576
