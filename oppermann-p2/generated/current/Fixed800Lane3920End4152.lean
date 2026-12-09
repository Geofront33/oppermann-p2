import Fixed800Lane3920End4144

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3920End4152

def state : State := ⟨⟨sharedWord% "Fixed800State4152-hard-up.bin", sharedWord% "Fixed800State4152-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State4152-mark-up.bin", sharedWord% "Fixed800State4152-mark-neg.bin"⟩,
  sharedWord% "Fixed800State4152-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 4144 Fixed800Lane3920End4144.state 8 = some state :=
  packedCheck% "extended groups 4144–4152 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3920 Fixed800Anchor3920.state 232 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    3920 224 8 Fixed800Anchor3920.state Fixed800Lane3920End4144.state state Fixed800Lane3920End4144.checked batch

end Fixed800Lane3920End4152
