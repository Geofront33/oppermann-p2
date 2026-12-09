import Fixed800Lane1416End1688

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1416End1696

def state : State := ⟨⟨sharedWord% "Fixed800State1696-hard-up.bin", sharedWord% "Fixed800State1696-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1696-mark-up.bin", sharedWord% "Fixed800State1696-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1696-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1688 Fixed800Lane1416End1688.state 8 = some state :=
  packedCheck% "extended groups 1688–1696 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1416 Fixed800Anchor1416.state 280 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1416 272 8 Fixed800Anchor1416.state Fixed800Lane1416End1688.state state Fixed800Lane1416End1688.checked batch

end Fixed800Lane1416End1696
