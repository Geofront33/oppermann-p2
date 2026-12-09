import Fixed800Lane1416End1672

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1416End1680

def state : State := ⟨⟨sharedWord% "Fixed800State1680-hard-up.bin", sharedWord% "Fixed800State1680-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1680-mark-up.bin", sharedWord% "Fixed800State1680-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1680-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1672 Fixed800Lane1416End1672.state 8 = some state :=
  packedCheck% "extended groups 1672–1680 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1416 Fixed800Anchor1416.state 264 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1416 256 8 Fixed800Anchor1416.state Fixed800Lane1416End1672.state state Fixed800Lane1416End1672.checked batch

end Fixed800Lane1416End1680
