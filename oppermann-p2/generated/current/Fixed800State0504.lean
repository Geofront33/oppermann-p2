import Fixed800State0496

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800State0504

def state : State := ⟨⟨sharedWord% "Fixed800State0504-hard-up.bin", sharedWord% "Fixed800State0504-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State0504-mark-up.bin", sharedWord% "Fixed800State0504-mark-neg.bin"⟩,
  sharedWord% "Fixed800State0504-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 496 Fixed800State0496.state 8 = some state :=
  packedCheck% "extended groups 496–504 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 0 Fixed800State0000.state 504 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0 0 496 8
    Fixed800State0000.state Fixed800State0496.state state Fixed800State0496.checked batch

end Fixed800State0504
