import Fixed800State0328

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800State0336

def state : State := ⟨⟨sharedWord% "Fixed800State0336-hard-up.bin", sharedWord% "Fixed800State0336-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State0336-mark-up.bin", sharedWord% "Fixed800State0336-mark-neg.bin"⟩,
  sharedWord% "Fixed800State0336-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 328 Fixed800State0328.state 8 = some state :=
  packedCheck% "extended groups 328–336 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 0 Fixed800State0000.state 336 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0 0 328 8
    Fixed800State0000.state Fixed800State0328.state state Fixed800State0328.checked batch

end Fixed800State0336
