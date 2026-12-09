import Fixed800Lane2808End2944

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane2808End2952

def state : State := ⟨⟨sharedWord% "Fixed800State2952-hard-up.bin", sharedWord% "Fixed800State2952-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State2952-mark-up.bin", sharedWord% "Fixed800State2952-mark-neg.bin"⟩,
  sharedWord% "Fixed800State2952-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 2944 Fixed800Lane2808End2944.state 8 = some state :=
  packedCheck% "extended groups 2944–2952 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 2808 Fixed800Anchor2808.state 144 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    2808 136 8 Fixed800Anchor2808.state Fixed800Lane2808End2944.state state Fixed800Lane2808End2944.checked batch

end Fixed800Lane2808End2952
