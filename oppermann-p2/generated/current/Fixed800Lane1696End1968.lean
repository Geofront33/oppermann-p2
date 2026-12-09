import Fixed800Lane1696End1960

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1696End1968

def state : State := ⟨⟨sharedWord% "Fixed800State1968-hard-up.bin", sharedWord% "Fixed800State1968-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1968-mark-up.bin", sharedWord% "Fixed800State1968-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1968-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1960 Fixed800Lane1696End1960.state 8 = some state :=
  packedCheck% "extended groups 1960–1968 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1696 Fixed800Anchor1696.state 272 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1696 264 8 Fixed800Anchor1696.state Fixed800Lane1696End1960.state state Fixed800Lane1696End1960.checked batch

end Fixed800Lane1696End1968
