import Fixed800Anchor0864

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane0864End0872

def state : State := ⟨⟨sharedWord% "Fixed800State0872-hard-up.bin", sharedWord% "Fixed800State0872-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State0872-mark-up.bin", sharedWord% "Fixed800State0872-mark-neg.bin"⟩,
  sharedWord% "Fixed800State0872-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 864 Fixed800Anchor0864.state 8 = some state :=
  packedCheck% "extended groups 864–872 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 864 Fixed800Anchor0864.state 8 = some state :=
  batch

end Fixed800Lane0864End0872
