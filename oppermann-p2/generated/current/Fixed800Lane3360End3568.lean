import Fixed800Lane3360End3560

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3360End3568

def state : State := ⟨⟨sharedWord% "Fixed800State3568-hard-up.bin", sharedWord% "Fixed800State3568-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3568-mark-up.bin", sharedWord% "Fixed800State3568-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3568-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3560 Fixed800Lane3360End3560.state 8 = some state :=
  packedCheck% "extended groups 3560–3568 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3360 Fixed800Anchor3360.state 208 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    3360 200 8 Fixed800Anchor3360.state Fixed800Lane3360End3560.state state Fixed800Lane3360End3560.checked batch

end Fixed800Lane3360End3568
