import Fixed800Lane1416End1432

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1416End1440

def state : State := ⟨⟨sharedWord% "Fixed800State1440-hard-up.bin", sharedWord% "Fixed800State1440-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1440-mark-up.bin", sharedWord% "Fixed800State1440-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1440-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1432 Fixed800Lane1416End1432.state 8 = some state :=
  packedCheck% "extended groups 1432–1440 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1416 Fixed800Anchor1416.state 24 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1416 16 8 Fixed800Anchor1416.state Fixed800Lane1416End1432.state state Fixed800Lane1416End1432.checked batch

end Fixed800Lane1416End1440
