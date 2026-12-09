import Fixed800Lane2528End2768

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane2528End2776

def state : State := ⟨⟨sharedWord% "Fixed800State2776-hard-up.bin", sharedWord% "Fixed800State2776-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State2776-mark-up.bin", sharedWord% "Fixed800State2776-mark-neg.bin"⟩,
  sharedWord% "Fixed800State2776-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 2768 Fixed800Lane2528End2768.state 8 = some state :=
  packedCheck% "extended groups 2768–2776 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 2528 Fixed800Anchor2528.state 248 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    2528 240 8 Fixed800Anchor2528.state Fixed800Lane2528End2768.state state Fixed800Lane2528End2768.checked batch

end Fixed800Lane2528End2776
