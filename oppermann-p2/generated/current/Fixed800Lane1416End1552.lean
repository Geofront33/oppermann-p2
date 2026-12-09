import Fixed800Lane1416End1544

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1416End1552

def state : State := ⟨⟨sharedWord% "Fixed800State1552-hard-up.bin", sharedWord% "Fixed800State1552-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1552-mark-up.bin", sharedWord% "Fixed800State1552-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1552-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1544 Fixed800Lane1416End1544.state 8 = some state :=
  packedCheck% "extended groups 1544–1552 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1416 Fixed800Anchor1416.state 136 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1416 128 8 Fixed800Anchor1416.state Fixed800Lane1416End1544.state state Fixed800Lane1416End1544.checked batch

end Fixed800Lane1416End1552
