import Fixed800Lane0864End0896

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane0864End0904

def state : State := ⟨⟨sharedWord% "Fixed800State0904-hard-up.bin", sharedWord% "Fixed800State0904-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State0904-mark-up.bin", sharedWord% "Fixed800State0904-mark-neg.bin"⟩,
  sharedWord% "Fixed800State0904-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 896 Fixed800Lane0864End0896.state 8 = some state :=
  packedCheck% "extended groups 896–904 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 864 Fixed800Anchor0864.state 40 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    864 32 8 Fixed800Anchor0864.state Fixed800Lane0864End0896.state state Fixed800Lane0864End0896.checked batch

end Fixed800Lane0864End0904
