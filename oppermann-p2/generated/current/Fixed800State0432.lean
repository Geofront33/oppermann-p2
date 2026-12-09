import Fixed800State0424

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800State0432

def state : State := ⟨⟨sharedWord% "Fixed800State0432-hard-up.bin", sharedWord% "Fixed800State0432-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State0432-mark-up.bin", sharedWord% "Fixed800State0432-mark-neg.bin"⟩,
  sharedWord% "Fixed800State0432-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 424 Fixed800State0424.state 8 = some state :=
  packedCheck% "extended groups 424–432 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 0 Fixed800State0000.state 432 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0 0 424 8
    Fixed800State0000.state Fixed800State0424.state state Fixed800State0424.checked batch

end Fixed800State0432
