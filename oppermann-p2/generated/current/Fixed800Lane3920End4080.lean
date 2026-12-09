import Fixed800Lane3920End4072

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3920End4080

def state : State := ⟨⟨sharedWord% "Fixed800State4080-hard-up.bin", sharedWord% "Fixed800State4080-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State4080-mark-up.bin", sharedWord% "Fixed800State4080-mark-neg.bin"⟩,
  sharedWord% "Fixed800State4080-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 4072 Fixed800Lane3920End4072.state 8 = some state :=
  packedCheck% "extended groups 4072–4080 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3920 Fixed800Anchor3920.state 160 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    3920 152 8 Fixed800Anchor3920.state Fixed800Lane3920End4072.state state Fixed800Lane3920End4072.checked batch

end Fixed800Lane3920End4080
