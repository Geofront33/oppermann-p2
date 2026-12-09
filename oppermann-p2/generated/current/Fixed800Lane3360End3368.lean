import Fixed800Anchor3360

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3360End3368

def state : State := ⟨⟨sharedWord% "Fixed800State3368-hard-up.bin", sharedWord% "Fixed800State3368-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3368-mark-up.bin", sharedWord% "Fixed800State3368-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3368-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3360 Fixed800Anchor3360.state 8 = some state :=
  packedCheck% "extended groups 3360–3368 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3360 Fixed800Anchor3360.state 8 = some state :=
  batch

end Fixed800Lane3360End3368
