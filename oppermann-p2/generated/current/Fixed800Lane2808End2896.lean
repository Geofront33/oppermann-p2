import Fixed800Lane2808End2888

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane2808End2896

def state : State := ⟨⟨sharedWord% "Fixed800State2896-hard-up.bin", sharedWord% "Fixed800State2896-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State2896-mark-up.bin", sharedWord% "Fixed800State2896-mark-neg.bin"⟩,
  sharedWord% "Fixed800State2896-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 2888 Fixed800Lane2808End2888.state 8 = some state :=
  packedCheck% "extended groups 2888–2896 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 2808 Fixed800Anchor2808.state 88 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    2808 80 8 Fixed800Anchor2808.state Fixed800Lane2808End2888.state state Fixed800Lane2808End2888.checked batch

end Fixed800Lane2808End2896
