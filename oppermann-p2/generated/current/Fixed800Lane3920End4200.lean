import Fixed800Lane3920End4192

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3920End4200

def state : State := ⟨⟨sharedWord% "Fixed800State4200-hard-up.bin", sharedWord% "Fixed800State4200-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State4200-mark-up.bin", sharedWord% "Fixed800State4200-mark-neg.bin"⟩,
  sharedWord% "Fixed800State4200-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 4192 Fixed800Lane3920End4192.state 8 = some state :=
  packedCheck% "extended groups 4192–4200 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3920 Fixed800Anchor3920.state 280 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    3920 272 8 Fixed800Anchor3920.state Fixed800Lane3920End4192.state state Fixed800Lane3920End4192.checked batch

end Fixed800Lane3920End4200
