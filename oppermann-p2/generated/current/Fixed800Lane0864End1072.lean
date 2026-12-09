import Fixed800Lane0864End1064

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane0864End1072

def state : State := ⟨⟨sharedWord% "Fixed800State1072-hard-up.bin", sharedWord% "Fixed800State1072-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State1072-mark-up.bin", sharedWord% "Fixed800State1072-mark-neg.bin"⟩,
  sharedWord% "Fixed800State1072-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 1064 Fixed800Lane0864End1064.state 8 = some state :=
  packedCheck% "extended groups 1064–1072 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 864 Fixed800Anchor0864.state 208 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    864 200 8 Fixed800Anchor0864.state Fixed800Lane0864End1064.state state Fixed800Lane0864End1064.checked batch

end Fixed800Lane0864End1072
