import Fixed800Lane1416End1528

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1416End1536

def state : State := ⟨⟨sharedWord% "Fixed800State1536-hard-up.bin", sharedWord% "Fixed800State1536-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1536-mark-up.bin", sharedWord% "Fixed800State1536-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1536-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1528 Fixed800Lane1416End1528.state 8 = some state :=
  packedCheck% "extended groups 1528–1536 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1416 Fixed800Anchor1416.state 120 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1416 112 8 Fixed800Anchor1416.state Fixed800Lane1416End1528.state state Fixed800Lane1416End1528.checked batch

end Fixed800Lane1416End1536
