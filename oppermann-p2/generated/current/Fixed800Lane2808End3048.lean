import Fixed800Lane2808End3040

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane2808End3048

def state : State := ⟨⟨sharedWord% "Fixed800State3048-hard-up.bin", sharedWord% "Fixed800State3048-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3048-mark-up.bin", sharedWord% "Fixed800State3048-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3048-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3040 Fixed800Lane2808End3040.state 8 = some state :=
  packedCheck% "extended groups 3040–3048 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 2808 Fixed800Anchor2808.state 240 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    2808 232 8 Fixed800Anchor2808.state Fixed800Lane2808End3040.state state Fixed800Lane2808End3040.checked batch

end Fixed800Lane2808End3048
