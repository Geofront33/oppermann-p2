import Fixed800Lane1976End1984

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1976End1992

def state : State := ⟨⟨sharedWord% "Fixed800State1992-hard-up.bin", sharedWord% "Fixed800State1992-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1992-mark-up.bin", sharedWord% "Fixed800State1992-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1992-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1984 Fixed800Lane1976End1984.state 8 = some state :=
  packedCheck% "extended groups 1984–1992 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1976 Fixed800Anchor1976.state 16 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1976 8 8 Fixed800Anchor1976.state Fixed800Lane1976End1984.state state Fixed800Lane1976End1984.checked batch

end Fixed800Lane1976End1992
