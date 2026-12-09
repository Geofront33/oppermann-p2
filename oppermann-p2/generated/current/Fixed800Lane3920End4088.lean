import Fixed800Lane3920End4080

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3920End4088

def state : State := ⟨⟨sharedWord% "Fixed800State4088-hard-up.bin", sharedWord% "Fixed800State4088-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State4088-mark-up.bin", sharedWord% "Fixed800State4088-mark-neg.bin"⟩,
  sharedWord% "Fixed800State4088-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 4080 Fixed800Lane3920End4080.state 8 = some state :=
  packedCheck% "extended groups 4080–4088 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3920 Fixed800Anchor3920.state 168 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    3920 160 8 Fixed800Anchor3920.state Fixed800Lane3920End4080.state state Fixed800Lane3920End4080.checked batch

end Fixed800Lane3920End4088
