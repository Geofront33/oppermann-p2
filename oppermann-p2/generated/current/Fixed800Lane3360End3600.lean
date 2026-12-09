import Fixed800Lane3360End3592

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3360End3600

def state : State := ⟨⟨sharedWord% "Fixed800State3600-hard-up.bin", sharedWord% "Fixed800State3600-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3600-mark-up.bin", sharedWord% "Fixed800State3600-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3600-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3592 Fixed800Lane3360End3592.state 8 = some state :=
  packedCheck% "extended groups 3592–3600 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3360 Fixed800Anchor3360.state 240 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    3360 232 8 Fixed800Anchor3360.state Fixed800Lane3360End3592.state state Fixed800Lane3360End3592.checked batch

end Fixed800Lane3360End3600
