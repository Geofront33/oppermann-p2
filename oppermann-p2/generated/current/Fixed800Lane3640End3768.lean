import Fixed800Lane3640End3760

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3640End3768

def state : State := ⟨⟨sharedWord% "Fixed800State3768-hard-up.bin", sharedWord% "Fixed800State3768-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3768-mark-up.bin", sharedWord% "Fixed800State3768-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3768-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3760 Fixed800Lane3640End3760.state 8 = some state :=
  packedCheck% "extended groups 3760–3768 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3640 Fixed800Anchor3640.state 128 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    3640 120 8 Fixed800Anchor3640.state Fixed800Lane3640End3760.state state Fixed800Lane3640End3760.checked batch

end Fixed800Lane3640End3768
