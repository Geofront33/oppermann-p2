import Fixed800Lane3360End3512

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3360End3520

def state : State := ⟨⟨sharedWord% "Fixed800State3520-hard-up.bin", sharedWord% "Fixed800State3520-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3520-mark-up.bin", sharedWord% "Fixed800State3520-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3520-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3512 Fixed800Lane3360End3512.state 8 = some state :=
  packedCheck% "extended groups 3512–3520 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3360 Fixed800Anchor3360.state 160 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    3360 152 8 Fixed800Anchor3360.state Fixed800Lane3360End3512.state state Fixed800Lane3360End3512.checked batch

end Fixed800Lane3360End3520
