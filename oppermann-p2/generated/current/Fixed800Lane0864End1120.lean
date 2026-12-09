import Fixed800Lane0864End1112

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane0864End1120

def state : State := ⟨⟨sharedWord% "Fixed800State1120-hard-up.bin", sharedWord% "Fixed800State1120-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1120-mark-up.bin", sharedWord% "Fixed800State1120-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1120-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1112 Fixed800Lane0864End1112.state 8 = some state :=
  packedCheck% "extended groups 1112–1120 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 864 Fixed800Anchor0864.state 256 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    864 248 8 Fixed800Anchor0864.state Fixed800Lane0864End1112.state state Fixed800Lane0864End1112.checked batch

end Fixed800Lane0864End1120
