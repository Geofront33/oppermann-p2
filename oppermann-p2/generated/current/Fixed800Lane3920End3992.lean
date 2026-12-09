import Fixed800Lane3920End3984

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3920End3992

def state : State := ⟨⟨sharedWord% "Fixed800State3992-hard-up.bin", sharedWord% "Fixed800State3992-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3992-mark-up.bin", sharedWord% "Fixed800State3992-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3992-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3984 Fixed800Lane3920End3984.state 8 = some state :=
  packedCheck% "extended groups 3984–3992 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3920 Fixed800Anchor3920.state 72 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    3920 64 8 Fixed800Anchor3920.state Fixed800Lane3920End3984.state state Fixed800Lane3920End3984.checked batch

end Fixed800Lane3920End3992
