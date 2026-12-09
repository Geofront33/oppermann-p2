import Fixed800Anchor1976

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1976End1984

def state : State := ⟨⟨sharedWord% "Fixed800State1984-hard-up.bin", sharedWord% "Fixed800State1984-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1984-mark-up.bin", sharedWord% "Fixed800State1984-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1984-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1976 Fixed800Anchor1976.state 8 = some state :=
  packedCheck% "extended groups 1976–1984 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1976 Fixed800Anchor1976.state 8 = some state :=
  batch

end Fixed800Lane1976End1984
