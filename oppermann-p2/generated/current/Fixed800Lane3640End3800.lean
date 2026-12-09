import Fixed800Lane3640End3792

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3640End3800

def state : State := ⟨⟨sharedWord% "Fixed800State3800-hard-up.bin", sharedWord% "Fixed800State3800-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3800-mark-up.bin", sharedWord% "Fixed800State3800-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3800-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3792 Fixed800Lane3640End3792.state 8 = some state :=
  packedCheck% "extended groups 3792–3800 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3640 Fixed800Anchor3640.state 160 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    3640 152 8 Fixed800Anchor3640.state Fixed800Lane3640End3792.state state Fixed800Lane3640End3792.checked batch

end Fixed800Lane3640End3800
