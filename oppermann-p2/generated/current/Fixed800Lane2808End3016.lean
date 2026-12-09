import Fixed800Lane2808End3008

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane2808End3016

def state : State := ⟨⟨sharedWord% "Fixed800State3016-hard-up.bin", sharedWord% "Fixed800State3016-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3016-mark-up.bin", sharedWord% "Fixed800State3016-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3016-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3008 Fixed800Lane2808End3008.state 8 = some state :=
  packedCheck% "extended groups 3008–3016 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 2808 Fixed800Anchor2808.state 208 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    2808 200 8 Fixed800Anchor2808.state Fixed800Lane2808End3008.state state Fixed800Lane2808End3008.checked batch

end Fixed800Lane2808End3016
