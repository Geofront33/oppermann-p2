import Fixed800Lane3360End3376

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3360End3384

def state : State := ⟨⟨sharedWord% "Fixed800State3384-hard-up.bin", sharedWord% "Fixed800State3384-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3384-mark-up.bin", sharedWord% "Fixed800State3384-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3384-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3376 Fixed800Lane3360End3376.state 8 = some state :=
  packedCheck% "extended groups 3376–3384 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3360 Fixed800Anchor3360.state 24 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    3360 16 8 Fixed800Anchor3360.state Fixed800Lane3360End3376.state state Fixed800Lane3360End3376.checked batch

end Fixed800Lane3360End3384
