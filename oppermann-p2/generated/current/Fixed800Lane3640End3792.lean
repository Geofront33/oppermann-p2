import Fixed800Lane3640End3784

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3640End3792

def state : State := ⟨⟨sharedWord% "Fixed800State3792-hard-up.bin", sharedWord% "Fixed800State3792-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3792-mark-up.bin", sharedWord% "Fixed800State3792-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3792-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3784 Fixed800Lane3640End3784.state 8 = some state :=
  packedCheck% "extended groups 3784–3792 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3640 Fixed800Anchor3640.state 152 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    3640 144 8 Fixed800Anchor3640.state Fixed800Lane3640End3784.state state Fixed800Lane3640End3784.checked batch

end Fixed800Lane3640End3792
