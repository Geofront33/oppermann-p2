import Fixed800State0264

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800State0272

def state : State := ⟨⟨sharedWord% "Fixed800State0272-hard-up.bin", sharedWord% "Fixed800State0272-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State0272-mark-up.bin", sharedWord% "Fixed800State0272-mark-neg.bin"⟩,
  sharedWord% "Fixed800State0272-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 264 Fixed800State0264.state 8 = some state :=
  packedCheck% "extended groups 264–272 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 0 Fixed800State0000.state 272 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0 0 264 8
    Fixed800State0000.state Fixed800State0264.state state Fixed800State0264.checked batch

end Fixed800State0272
