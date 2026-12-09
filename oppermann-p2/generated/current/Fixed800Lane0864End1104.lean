import Fixed800Lane0864End1096

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane0864End1104

def state : State := ⟨⟨sharedWord% "Fixed800State1104-hard-up.bin", sharedWord% "Fixed800State1104-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1104-mark-up.bin", sharedWord% "Fixed800State1104-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1104-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1096 Fixed800Lane0864End1096.state 8 = some state :=
  packedCheck% "extended groups 1096–1104 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 864 Fixed800Anchor0864.state 240 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    864 232 8 Fixed800Anchor0864.state Fixed800Lane0864End1096.state state Fixed800Lane0864End1096.checked batch

end Fixed800Lane0864End1104
