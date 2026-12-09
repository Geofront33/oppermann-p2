import Fixed800State0064

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800State0072

def state : State := ⟨⟨sharedWord% "Fixed800State0072-hard-up.bin", sharedWord% "Fixed800State0072-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State0072-mark-up.bin", sharedWord% "Fixed800State0072-mark-neg.bin"⟩,
  sharedWord% "Fixed800State0072-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 64 Fixed800State0064.state 8 = some state :=
  packedCheck% "extended groups 64–72 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 0 Fixed800State0000.state 72 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0 0 64 8
    Fixed800State0000.state Fixed800State0064.state state Fixed800State0064.checked batch

end Fixed800State0072
