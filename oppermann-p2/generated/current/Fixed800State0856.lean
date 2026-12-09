import Fixed800State0848

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800State0856

def state : State := ⟨⟨sharedWord% "Fixed800State0856-hard-up.bin", sharedWord% "Fixed800State0856-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State0856-mark-up.bin", sharedWord% "Fixed800State0856-mark-neg.bin"⟩,
  sharedWord% "Fixed800State0856-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 848 Fixed800State0848.state 8 = some state :=
  packedCheck% "extended groups 848–856 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 0 Fixed800State0000.state 856 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0 0 848 8
    Fixed800State0000.state Fixed800State0848.state state Fixed800State0848.checked batch

end Fixed800State0856
