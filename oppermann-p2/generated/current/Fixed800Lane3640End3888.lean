import Fixed800Lane3640End3880

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3640End3888

def state : State := ⟨⟨sharedWord% "Fixed800State3888-hard-up.bin", sharedWord% "Fixed800State3888-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3888-mark-up.bin", sharedWord% "Fixed800State3888-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3888-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3880 Fixed800Lane3640End3880.state 8 = some state :=
  packedCheck% "extended groups 3880–3888 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3640 Fixed800Anchor3640.state 248 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    3640 240 8 Fixed800Anchor3640.state Fixed800Lane3640End3880.state state Fixed800Lane3640End3880.checked batch

end Fixed800Lane3640End3888
