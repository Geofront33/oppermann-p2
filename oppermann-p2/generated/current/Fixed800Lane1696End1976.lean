import Fixed800Lane1696End1968

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1696End1976

def state : State := ⟨⟨sharedWord% "Fixed800State1976-hard-up.bin", sharedWord% "Fixed800State1976-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1976-mark-up.bin", sharedWord% "Fixed800State1976-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1976-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1968 Fixed800Lane1696End1968.state 8 = some state :=
  packedCheck% "extended groups 1968–1976 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1696 Fixed800Anchor1696.state 280 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1696 272 8 Fixed800Anchor1696.state Fixed800Lane1696End1968.state state Fixed800Lane1696End1968.checked batch

end Fixed800Lane1696End1976
