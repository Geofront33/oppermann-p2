import Fixed800Lane2528End2712

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane2528End2720

def state : State := ⟨⟨sharedWord% "Fixed800State2720-hard-up.bin", sharedWord% "Fixed800State2720-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State2720-mark-up.bin", sharedWord% "Fixed800State2720-mark-neg.bin"⟩,
  sharedWord% "Fixed800State2720-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 2712 Fixed800Lane2528End2712.state 8 = some state :=
  packedCheck% "extended groups 2712–2720 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 2528 Fixed800Anchor2528.state 192 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    2528 184 8 Fixed800Anchor2528.state Fixed800Lane2528End2712.state state Fixed800Lane2528End2712.checked batch

end Fixed800Lane2528End2720
