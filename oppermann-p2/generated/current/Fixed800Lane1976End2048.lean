import Fixed800Lane1976End2040

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane1976End2048

def state : State := ⟨⟨sharedWord% "Fixed800State2048-hard-up.bin", sharedWord% "Fixed800State2048-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State2048-mark-up.bin", sharedWord% "Fixed800State2048-mark-neg.bin"⟩,
  sharedWord% "Fixed800State2048-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 2040 Fixed800Lane1976End2040.state 8 = some state :=
  packedCheck% "extended groups 2040–2048 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 1976 Fixed800Anchor1976.state 72 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    1976 64 8 Fixed800Anchor1976.state Fixed800Lane1976End2040.state state Fixed800Lane1976End2040.checked batch

end Fixed800Lane1976End2048
