import Fixed800Lane1416End1576

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1416End1584

def state : State := ⟨⟨sharedWord% "Fixed800State1584-hard-up.bin", sharedWord% "Fixed800State1584-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1584-mark-up.bin", sharedWord% "Fixed800State1584-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1584-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1576 Fixed800Lane1416End1576.state 8 = some state :=
  packedCheck% "extended groups 1576–1584 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1416 Fixed800Anchor1416.state 168 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1416 160 8 Fixed800Anchor1416.state Fixed800Lane1416End1576.state state Fixed800Lane1416End1576.checked batch

end Fixed800Lane1416End1584
