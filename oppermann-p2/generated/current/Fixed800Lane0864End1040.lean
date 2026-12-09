import Fixed800Lane0864End1032

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane0864End1040

def state : State := ⟨⟨sharedWord% "Fixed800State1040-hard-up.bin", sharedWord% "Fixed800State1040-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1040-mark-up.bin", sharedWord% "Fixed800State1040-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1040-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1032 Fixed800Lane0864End1032.state 8 = some state :=
  packedCheck% "extended groups 1032–1040 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 864 Fixed800Anchor0864.state 176 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    864 168 8 Fixed800Anchor0864.state Fixed800Lane0864End1032.state state Fixed800Lane0864End1032.checked batch

end Fixed800Lane0864End1040
