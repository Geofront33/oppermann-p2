import Fixed800Lane2808End2864

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane2808End2872

def state : State := ⟨⟨sharedWord% "Fixed800State2872-hard-up.bin", sharedWord% "Fixed800State2872-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State2872-mark-up.bin", sharedWord% "Fixed800State2872-mark-neg.bin"⟩,
  sharedWord% "Fixed800State2872-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 2864 Fixed800Lane2808End2864.state 8 = some state :=
  packedCheck% "extended groups 2864–2872 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 2808 Fixed800Anchor2808.state 64 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    2808 56 8 Fixed800Anchor2808.state Fixed800Lane2808End2864.state state Fixed800Lane2808End2864.checked batch

end Fixed800Lane2808End2872
