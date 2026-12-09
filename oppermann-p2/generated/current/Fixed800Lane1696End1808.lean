import Fixed800Lane1696End1800

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1696End1808

def state : State := ⟨⟨sharedWord% "Fixed800State1808-hard-up.bin", sharedWord% "Fixed800State1808-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1808-mark-up.bin", sharedWord% "Fixed800State1808-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1808-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1800 Fixed800Lane1696End1800.state 8 = some state :=
  packedCheck% "extended groups 1800–1808 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1696 Fixed800Anchor1696.state 112 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1696 104 8 Fixed800Anchor1696.state Fixed800Lane1696End1800.state state Fixed800Lane1696End1800.checked batch

end Fixed800Lane1696End1808
