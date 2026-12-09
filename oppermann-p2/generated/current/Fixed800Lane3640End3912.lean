import Fixed800Lane3640End3904

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3640End3912

def state : State := ⟨⟨sharedWord% "Fixed800State3912-hard-up.bin", sharedWord% "Fixed800State3912-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3912-mark-up.bin", sharedWord% "Fixed800State3912-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3912-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3904 Fixed800Lane3640End3904.state 8 = some state :=
  packedCheck% "extended groups 3904–3912 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3640 Fixed800Anchor3640.state 272 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    3640 264 8 Fixed800Anchor3640.state Fixed800Lane3640End3904.state state Fixed800Lane3640End3904.checked batch

end Fixed800Lane3640End3912
