import Fixed800Lane3360End3584

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3360End3592

def state : State := ⟨⟨sharedWord% "Fixed800State3592-hard-up.bin", sharedWord% "Fixed800State3592-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3592-mark-up.bin", sharedWord% "Fixed800State3592-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3592-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3584 Fixed800Lane3360End3584.state 8 = some state :=
  packedCheck% "extended groups 3584–3592 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3360 Fixed800Anchor3360.state 232 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    3360 224 8 Fixed800Anchor3360.state Fixed800Lane3360End3584.state state Fixed800Lane3360End3584.checked batch

end Fixed800Lane3360End3592
