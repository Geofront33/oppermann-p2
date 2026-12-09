import Fixed800Lane3640End3912

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3640End3920

def state : State := ⟨⟨sharedWord% "Fixed800State3920-hard-up.bin", sharedWord% "Fixed800State3920-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3920-mark-up.bin", sharedWord% "Fixed800State3920-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3920-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3912 Fixed800Lane3640End3912.state 8 = some state :=
  packedCheck% "extended groups 3912–3920 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3640 Fixed800Anchor3640.state 280 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    3640 272 8 Fixed800Anchor3640.state Fixed800Lane3640End3912.state state Fixed800Lane3640End3912.checked batch

end Fixed800Lane3640End3920
