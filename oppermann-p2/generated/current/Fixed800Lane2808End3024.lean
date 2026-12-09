import Fixed800Lane2808End3016

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane2808End3024

def state : State := ⟨⟨sharedWord% "Fixed800State3024-hard-up.bin", sharedWord% "Fixed800State3024-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3024-mark-up.bin", sharedWord% "Fixed800State3024-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3024-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3016 Fixed800Lane2808End3016.state 8 = some state :=
  packedCheck% "extended groups 3016–3024 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 2808 Fixed800Anchor2808.state 216 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    2808 208 8 Fixed800Anchor2808.state Fixed800Lane2808End3016.state state Fixed800Lane2808End3016.checked batch

end Fixed800Lane2808End3024
