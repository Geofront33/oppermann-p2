import Fixed800Lane2528End2752

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane2528End2760

def state : State := ⟨⟨sharedWord% "Fixed800State2760-hard-up.bin", sharedWord% "Fixed800State2760-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State2760-mark-up.bin", sharedWord% "Fixed800State2760-mark-neg.bin"⟩,
  sharedWord% "Fixed800State2760-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 2752 Fixed800Lane2528End2752.state 8 = some state :=
  packedCheck% "extended groups 2752–2760 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 2528 Fixed800Anchor2528.state 232 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    2528 224 8 Fixed800Anchor2528.state Fixed800Lane2528End2752.state state Fixed800Lane2528End2752.checked batch

end Fixed800Lane2528End2760
